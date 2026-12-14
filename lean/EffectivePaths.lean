import EffectiveGate
namespace AckermannBVASS.Joint.Effective
def Earlier (m : List Level) :=
  ∀ {n} (P : Presburger n) (L : List (Atom n)), Down (L.map Atom.level) m → Family (solution P L)

def union {X : Vec n → Prop} (L : List α) (Y : α → Vec n → Prop)
    (each : ∀ i ∈ L, Family (Y i)) (eq : ∀ x, X x ↔ ∃ i ∈ L, Y i x) :
    Family X :=
  (Family.union L Y each).rewriteTo (fun x => (eq x).symm)

def replace (P : Presburger n) (u v : List (Atom n)) (a : Atom n)
    (ih : Earlier ((u ++ a::v).map Atom.level)) (r : Reduction a P.holds) :
    Family (solution P (u ++ a::v)) := by
  obtain ⟨cs,spec⟩ := r
  let Y := fun c : Case a => fun x => P.holds x ∧ tests u x ∧ c.holds x ∧ tests v x
  apply union cs Y
  · intro c _
    let Q := (P.rename c.free).and c.guard
    let B := (u.map (·.shift c.free)) ++ c.list ++ (v.map (·.shift c.free))
    let A := ih Q B (down c.small u c.free)
    refine (A.projectTo c.free).rewriteTo ?_
    intro x
    simp only [imageAt,Q,B,solution,Presburger.holds,Presburger.rename_correct,cat,shift,Y,Case.holds]
    constructor
    · rintro ⟨z,⟨⟨hp,hg⟩,⟨hu,hc⟩,hv⟩,rfl⟩
      exact ⟨hp,hu,⟨z,⟨hg,hc⟩,rfl⟩,hv⟩
    · rintro ⟨hp,hu,⟨z,⟨hg,hc⟩,rfl⟩,hv⟩
      exact ⟨z,⟨⟨hp,hg⟩,⟨hu,hc⟩,hv⟩,rfl⟩
  · intro x
    rw [solution,cat]
    have e : tests (a::v) x ↔ a.test.holds x ∧ tests v x := by simp [tests]
    rw [e]
    constructor
    · rintro ⟨hp,hu,h,hv⟩
      obtain ⟨c,hc,t⟩ := (spec x hp).mp h
      exact ⟨c,hc,hp,hu,t,hv⟩
    · rintro ⟨c,hc,hp,hu,t,hv⟩
      exact ⟨hp,hu,(spec x hp).mpr ⟨c,hc,t⟩,hv⟩


def smaller (L : LinearChart n) (A : List (Atom n)) (ih : Earlier (A.map Atom.level))
    (h : Split L A) : Family (chart L A) := by
  obtain ⟨u,v,a,rfl,r⟩ := h
  have eq : (inChart L).holds = L.holds := funext fun x => propext (inChart_spec ..)
  let z : Reduction a (inChart L).holds := ⟨r.val,by rw [eq]; exact r.property⟩
  exact (replace (inChart L) u v a ih z).rewriteTo
    (by simp only [solution,eq,chart,iff_self,forall_const])

def chartSolve (L : LinearChart n) (A : List (Atom n)) (ih : Earlier (A.map Atom.level))
    (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x) : Family (chart L A) := by
  match select L A inc with
  | .inl h => exact smaller L A ih h
  | .inr ps =>
    let z := ps.deep L A
    let N := z.val.1
    let C := z.val.2
    have cover := z.property
    let rest := LinearChart.shallow (N+2) L.1 L.2
    have solved : Family (fun x => ∃ U ∈ rest, chart U A x) := by
      apply union rest (fun U => chart U A) _ (fun _ => Iff.rfl)
      intro U mem
      have incl := (LinearChart.shallow_correct _ _ _ mem).2
      exact chartSolve U A ih (fun a m x h => inc a m x (incl x h))
    let F := solved
    have inc (x) : (∃ U ∈ rest, chart U A x) → chart L A x := by
      rintro ⟨U,mem,h,t⟩
      exact ⟨(LinearChart.shallow_correct _ _ _ mem).2 _ h,t⟩
    refine ⟨C ++ F.colours.map (fun c => c.mono inc),?_⟩
    rintro x ⟨h,t⟩
    rcases L.deep_or_shallow (N+2) h with e | ⟨U,mem,ok⟩
    · obtain ⟨c,m,hc⟩ := cover x ⟨e,t⟩
      exact ⟨c,List.mem_append_left _ m,hc⟩
    obtain ⟨c,m,hc⟩ := F.covers x ⟨U,mem,ok,t⟩
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩),hc⟩
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ mem).1

def step (P : Presburger n) (A : List (Atom n)) (ih : Earlier (A.map Atom.level)) :
    Family (solution P A) := by
  let G := fun a : Atom n => (rule a).guard
  let Q := P.and (.all (A.map G))
  let S := Charts.arith Q
  have eq (x) : S.holds x ↔ P.holds x ∧ ∀ a ∈ A, (G a).holds x := by
    simp only [S,Charts.correct,Q,Presburger.holds,Presburger.all_correct,List.forall_mem_map]
  apply union S (fun L => chart L A)
  · intro L m
    exact chartSolve L A ih (fun a ha x hx => ((eq x).mp ⟨L,m,hx⟩).2 a ha)
  · intro x
    constructor
    · rintro ⟨h,t⟩
      obtain ⟨L,m,hx⟩ := (eq x).mpr ⟨h,fun a ha => (rule a).necessary x (t a ha)⟩
      exact ⟨L,m,hx,t⟩
    · rintro ⟨L,m,h,t⟩
      exact ⟨((eq x).mp ⟨L,m,h⟩).1,t⟩


local instance : WellFoundedRelation (List Level) := ⟨Down,descent⟩
def solve (P : Presburger n) (A : List (Atom n)) : Family (solution P A) :=
  step P A (fun Q B _ => solve Q B)
termination_by A.map Atom.level
decreasing_by assumption
end AckermannBVASS.Joint.Effective
