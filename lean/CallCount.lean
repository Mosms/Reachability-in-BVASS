import StageSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme PlaneRank

abbrev Cost := ∀ {n : Nat}, List (Atom n) → Presburger n → Nat

def prepWork (next : Cost) : Nat → Cost
  | 0,_,_,_ => 1
  | t+1,_,A,P => match scan A with
    | .inr _ => 1+next A P
    | .inl z => 1+(z.lower.val.map fun c => prepWork next t (update z.before z.after c)
      ((P.rename c.free).and c.guard)).sum

def chartWork (next : Cost) (A : List (Atom n)) (L : LinearChart n) (inc : Admits A L) : Nat :=
  match select L A inc with
  | .inl z => 1+(z.lower.val.map fun c => next (update z.before z.after c) (newFormula L c)).sum
  | .inr ps =>
    let N := (ps.deep L A).val.1
    let R := LinearChart.shallow (N+2) L.1 L.2
    1 + (R.attach.map fun u => chartWork next A u.val (fun a m x h =>
      inc a m x ((LinearChart.shallow_correct _ _ _ u.property).2 x h))).sum
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ u.property).1

def nodeWork (next : Cost) (A : List (Atom n)) (P : Presburger n) : Nat :=
  1+((Charts.arith (guarded P A)).attach.map fun L =>
    chartWork next A L.val (admitted L.property)).sum

def allWork (fuel : Nat) : Nat → Cost
  | 0,_,_,_ => 1
  | t+1,_,A,P => nodeWork (prepWork (allWork fuel t) fuel) A P

theorem weighted (L : List α) (f g : α → Nat) (h : ∀ a ∈ L, f a ≤ g a * b) :
    (L.map f).sum ≤ (L.map g).sum * b := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (h a List.mem_cons_self) (ih (fun i m => h i (List.mem_cons_of_mem _ m)))

variable {A : List (Atom n)} {P : Presburger n} {B : List (Atom r)} {Q : Presburger r}

theorem prep_bound (next : Cost) (t : Nat) (path : Trace A P B Q l)
    (h : ∀ {m k} {C : List (Atom m)} {R : Presburger m}, Trace A P C R k →
      (∀ a ∈ C, Normal a) → next C R ≤ b) :
    prepWork next t B Q ≤ visits t B * (1+b) := by
  induction t generalizing r l with
  | zero => simp [prepWork,visits]
  | succ t ih =>
    rw [prepWork,visits]
    split
    · rename_i z e
      simp only [e,Nat.one_mul]
      exact Nat.add_le_add_left (h path z.down) 1
    · rename_i z e
      simp only [e]
      rw [Nat.add_mul,Nat.one_mul]
      apply Nat.add_le_add (Nat.le_add_right ..)
      apply weighted
      intro c m
      exact ih (.next path e c m)


def EdgeCost (next : Cost) (A : List (Atom n)) (P : Presburger n) (u b : Nat) :=
  ∀ L ∈ Charts.arith (guarded P A), ∀ {V l}, Shifts A L V l →
    ∀ (inc : Admits A V) (z : Split V A), select V A inc = .inl z →
      z.lower.val.length ≤ u ∧ ∀ c ∈ z.lower.val,
        next (update z.before z.after c) (newFormula V c) ≤ b

theorem chart_bound {next : Cost} (h : EdgeCost next A P u b)
    {L V : LinearChart n} (m : L ∈ Charts.arith (guarded P A))
    (t : Shifts A L V l) (inc : Admits A V) :
    chartWork next A V inc ≤ calls A V inc * (1+u*b) := by
  rw [chartWork,calls]
  split
  · rename_i z e
    obtain ⟨r,s⟩ := h L m t inc z e
    simp only [e,Nat.one_mul]
    exact Nat.add_le_add_left (Nat.le_trans (sum_map _ _ s) (Nat.mul_le_mul_right _ r)) _
  rename_i ps e
  simp only [e]
  rw [Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add (Nat.le_add_right ..)
  apply weighted
  intro y _
  exact chart_bound h m (ShiftsTail t ⟨inc,ps,e,rfl⟩ y.property) _
termination_by V.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ y.property).1

theorem node_bound {next : Cost} (h : EdgeCost next A P u b) :
    nodeWork next A P ≤ 1+forest P A*(1+u*b) := by
  apply Nat.add_le_add_left
  apply weighted
  intro y _
  exact chart_bound h y.property .stop _
end AckermannBVASS.Joint.Effective.Geometric
