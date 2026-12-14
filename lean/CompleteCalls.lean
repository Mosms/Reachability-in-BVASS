import PathCalls
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

abbrev Done := ∀ {n : Nat}, List (Atom n) → Presburger n → Prop

def prepDone (next : Done) : Nat → Done
  | 0,_,_,_ => False
  | t+1,_,A,P => match scan A with
    | .inr _ => next A P
    | .inl z => ∀ c ∈ z.lower.val, prepDone next t (update z.before z.after c) ((P.rename c.free).and c.guard)

def chartDone (next : Done) (A : List (Atom n)) (L : LinearChart n) (inc : Admits A L) : Prop :=
  match select L A inc with
  | .inl z => ∀ c ∈ z.lower.val, next (update z.before z.after c) (newFormula L c)
  | .inr ps =>
    let N := (ps.deep L A).val.1
    let R := LinearChart.shallow (N+2) L.1 L.2
    ∀ u : {u // u ∈ R}, chartDone next A u.val (fun a m x h =>
      inc a m x ((LinearChart.shallow_correct _ _ _ u.property).2 x h))
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ u.property).1

def nodeDone (next : Done) (A : List (Atom n)) (P : Presburger n) : Prop :=
  ∀ L : {L // L ∈ Charts.arith (guarded P A)}, chartDone next A L.val (admitted L.property)

def allDone (fuel : Nat) : Nat → Done
  | 0,_,_,_ => False
  | t+1,_,A,P => nodeDone (prepDone (allDone fuel t) fuel) A P

def Enough (w : Cost) (d : Done) (b : Nat) :=
  ∀ {n} (A : List (Atom n)) (P : Presburger n), w A P ≤ b → d A P

theorem part_le (L : List α) (f : α → Nat) (h : 1+(L.map f).sum ≤ b) (m : x ∈ L) :
    f x < b := by
  have := Siblings.summand (List.mem_map.mpr ⟨_,m,rfl⟩ : f x ∈ L.map f)
  omega

theorem prep_enough {w : Cost} {d : Done} (h : Enough w d b) (t : Nat) :
    Enough (prepWork w t) (prepDone d t) (min t b) := by
  induction t with
  | zero =>
    intro n A P g
    simp [prepWork] at g
  | succ t ih =>
    intro n A P g
    dsimp only at g ⊢
    rw [prepWork] at g
    rw [prepDone]
    split
    · rename_i z e
      simp only [e] at g
      exact h _ _ (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans g (Nat.min_le_right ..)))
    rename_i z e
    simp only [e] at g
    intro c m
    have q := part_le _ _ g m
    exact ih _ _ (Nat.le_min.mpr ⟨(Nat.le_of_lt_succ (Nat.lt_of_lt_of_le q (Nat.min_le_left ..))),
      (Nat.le_of_lt (Nat.lt_of_lt_of_le q (Nat.min_le_right ..)))⟩)

theorem chart_enough {w : Cost} {d : Done} (h : Enough w d b)
    (A : List (Atom n)) (L : LinearChart n) (inc : Admits A L)
    (g : chartWork w A L inc ≤ b+1) : chartDone d A L inc := by
  rw [chartWork] at g
  rw [chartDone]
  split
  · rename_i z e
    simp only [e] at g
    intro c m
    have v := part_le _ _ g m
    exact h _ _ (Nat.le_of_lt_succ v)
  rename_i ps e
  simp only [e] at g
  dsimp only
  intro y
  have v := part_le _ _ g (List.mem_attach _ y)
  exact chart_enough h A y.val _ (Nat.le_of_lt v)
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ y.property).1

theorem all_enough (fuel t : Nat) : Enough (allWork fuel t) (allDone fuel t) (min fuel t) := by
  induction t with
  | zero =>
    intro n A P g
    simp [allWork] at g
  | succ t ih =>
    intro n A P g
    dsimp only at g ⊢
    rw [allWork,nodeWork] at g
    rw [allDone,nodeDone]
    intro y
    have q := part_le _ _ g (List.mem_attach _ y)
    exact chart_enough (prep_enough ih fuel) A y.val _ (by omega)

theorem complete_calls (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ a ∈ A, a.rank ≤ R) →
    let t := budget (max 2 R) k s
    prepDone (allDone t t) t A P ∧ prepWork (allWork t t) t A P ≤ t := by
  obtain ⟨k,h⟩ := path_calls D
  refine ⟨k,?_⟩
  intro s n R A P g r
  let t := budget (max 2 R) k s
  have le := h g r t t t
  exact ⟨prep_enough (all_enough t t) t A P (by simpa [t] using le),le⟩
end AckermannBVASS.Joint.Effective.Geometric
