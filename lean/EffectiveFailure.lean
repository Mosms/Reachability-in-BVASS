import EffectiveCut

namespace AckermannBVASS.Joint.Effective
open Invariant

def Reduction (a : Atom n) (X : Vec n → Prop) :=
  {L : List (Case a) // ∀ x, X x → (a.test.holds x ↔ ∃ c ∈ L, c.holds x)}

section
variable (V : OrdinaryVASS (d+1)) (p q : Fin V.states) (i j : Fin (d+1) → Fin n)
    (b : Vec (d+1))
def expressStored (a : Atom n) (dim : a.test.dimension = d+1) (ok : Rank V a.rank) :
    Express a (stored V p q i j b) := by
  unfold stored
  apply indexed
  intro k
  apply indexed
  intro u
  apply indexed
  intro v
  let W := V.projectBounded k (UnaryPrune.bound V b)
  let t := atom W (next_ok k (UnaryPrune.bound V b) ok) (packState (p,u)) (packState (q,v))
    (dropCoordinate k i) (dropCoordinate k j)
  have small : Less t.level a.level :=
    by
      change Less (nextRank V k a.rank,d,W.states) (a.rank,a.test.dimension,a.test.vass.states)
      by_cases same : nextRank V k a.rank = a.rank
      · rw [same]
        exact .right _ (.left _ _ (show d < a.test.dimension by omega))
      · exact .left _ _ (show nextRank V k a.rank < a.rank by
          have le : nextRank V k a.rank ≤ a.rank := by unfold nextRank; split <;> omega
          omega)
  apply (one t small ((pin (i k) u.val).and (pin (j k) v.val))).congr
  intro x
  simp only [Presburger.holds,pin_spec,and_assoc]
  rfl

end

def reduceFailure {L : LinearChart n} (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (a : Atom n) (dim : a.test.dimension = d) (ok : Rank V a.rank)
    (eq : ∀ x, a.test.holds x ↔ Path V.graph p (project i x) q (project j x))
    (b : Vec d) (no : ¬ ∃ x, L.holds x ∧ CoverAt V.graph b p (project i x)) : Reduction a L.holds := by
  cases d with
  | zero =>
    have h : L.holds L.1 := Dimension.basePoint L
    exact False.elim (no ⟨_,h,p,_,.nil,fun i => Fin.elim0 i⟩)
  | succ d =>
    obtain ⟨cases,spec⟩ := expressStored V p q i j b a dim ok
    refine ⟨cases,fun x hx => (eq x).trans ((failure V p q i j b x ?_).trans (spec x))⟩
    exact fun hit => no ⟨x,hx,hit⟩

end AckermannBVASS.Joint.Effective
