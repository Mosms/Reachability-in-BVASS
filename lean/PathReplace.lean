import PathOrder

namespace AckermannBVASS.Joint

def tests (L : List (Atom n)) (x : Vec n) := ∀ a ∈ L, a.test.holds x
def solution (P : Presburger n) (L : List (Atom n)) (x : Vec n) := P.holds x ∧ tests L x

theorem cat (A B : List (Atom n)) (x : Vec n) :
    tests (A++B) x ↔ tests A x ∧ tests B x := by simp only [tests,List.forall_mem_append]

theorem shift (L : List (Atom n)) (f : Fin n → Fin k) (x : Vec k) :
    tests (L.map (·.shift f)) x ↔ tests L (project f x) := by
  simp [tests,Atom.shift]; rfl

structure Case (a : Atom n) where
  dim : Nat
  free : Fin n → Fin dim
  guard : Presburger dim
  list : List (Atom dim)
  small : ∀ t ∈ list, Less t.level a.level

def Case.holds {a : Atom n} (c : Case a) := imageAt c.free (solution c.guard c.list)

def Reduce (a : Atom n) (X : Vec n → Prop) :=
  ∃ L : List (Case a), ∀ x, X x → (a.test.holds x ↔ ∃ c ∈ L, c.holds x)

def Solved (X : Vec n → Prop) := Nonempty (Family X)
def Earlier (m : List Level) :=
  ∀ {n} (P : Presburger n) (L : List (Atom n)), Down (L.map Atom.level) m → Solved (solution P L)

theorem union {X : Vec n → Prop} (L : List α) (Y : α → Vec n → Prop)
    (each : ∀ i ∈ L, Solved (Y i)) (eq : ∀ x, X x ↔ ∃ i ∈ L, Y i x) :
    Solved X :=
  ⟨(Family.union L Y (fun i h => Classical.choice (each i h))).rewriteTo (fun x => (eq x).symm)⟩

theorem replace (P : Presburger n) (L : List (Atom n)) (ih : Earlier (L.map Atom.level))
    (m : a ∈ L) (r : Reduce a P.holds) : Solved (solution P L) := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem m
  obtain ⟨cs,spec⟩ := r
  let Y := fun c : Case a => fun x => P.holds x ∧ tests u x ∧ c.holds x ∧ tests v x
  apply union cs Y
  · intro c _
    let Q := (P.rename c.free).and c.guard
    let B := (u.map (·.shift c.free)) ++ c.list ++ (v.map (·.shift c.free))
    obtain ⟨A⟩ := ih Q B (down c.small u c.free)
    refine ⟨(A.projectTo c.free).rewriteTo ?_⟩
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

end AckermannBVASS.Joint
