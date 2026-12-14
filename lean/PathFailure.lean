import ProjectRank
import PathCut
import PathCover

namespace AckermannBVASS.Joint
open Invariant

def Unbounded (V : OrdinaryVASS d) (p : Fin V.states) (i : Fin d → Fin n) (L : LinearChart n) :=
  ∀ b : Vec d, ∃ x, L.holds x ∧ CoverAt V.graph b p (project i x)

def pin (i : Fin n) (a : Nat) : Presburger n := .equal (coordinateRow i) (-(a : Int))

theorem pin_spec (i : Fin n) (a : Nat) (x : Vec n) : (pin i a).holds x ↔ x i = a := by
  simp only [pin,Presburger.holds,affine_coordinateRow]
  omega

variable (V : OrdinaryVASS (d+1)) (p q : Fin V.states) (i j : Fin (d+1) → Fin n)
    (b : Vec (d+1))
local notation "B" => UnaryPrune.bound V b

def stored (x : Vec n) :=
  ∃ k : Fin (d+1), ∃ u v : Fin (B+1), x (i k) = u.val ∧ x (j k) = v.val ∧
    Path (V.projectBounded k B).graph (packState (p,u)) (dropCoordinate k (project i x))
      (packState (q,v)) (dropCoordinate k (project j x))

theorem expressStored (a : Atom n) (dim : a.test.dimension = d+1) (ok : Rank V a.rank) :
    Express a (stored V p q i j b) := by
  unfold stored
  apply indexed
  intro k
  apply indexed
  intro u
  apply indexed
  intro v
  let W := V.projectBounded k B
  let t := atom W (next_ok k B ok) (packState (p,u)) (packState (q,v))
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

theorem failure (x : Vec n) (bad : ¬ CoverAt V.graph b p (project i x)) :
    Path V.graph p (project i x) q (project j x) ↔ stored V p q i j b x := by
  rw [UnaryPrune.reduce V b _ _ p q bad]
  constructor
  · rintro ⟨k,h,l,t⟩
    exact ⟨k,_,_,rfl,rfl,t⟩
  · rintro ⟨k,⟨u,hu⟩,⟨v,hv⟩,e,f,t⟩
    dsimp at e f
    subst u v
    exact ⟨k,Nat.le_of_lt_succ hu,Nat.le_of_lt_succ hv,t⟩

theorem reduceFailure {L : LinearChart n} (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (a : Atom n) (dim : a.test.dimension = d) (ok : Rank V a.rank)
    (eq : ∀ x, a.test.holds x ↔ Path V.graph p (project i x) q (project j x))
    (b : Vec d) (no : ¬ ∃ x, L.holds x ∧ CoverAt V.graph b p (project i x)) : Reduce a L.holds := by
  cases d with
  | zero =>
    have h : L.holds L.1 := Dimension.basePoint L
    exact (no ⟨_,h,p,_,.nil,fun i => Fin.elim0 i⟩).elim
  | succ d =>
    obtain ⟨cases,spec⟩ := expressStored V p q i j b a dim ok
    refine ⟨cases,fun x hx => (eq x).trans ((failure V p q i j b x ?_).trans (spec x))⟩
    exact fun hit => no ⟨x,hx,hit⟩

end AckermannBVASS.Joint
