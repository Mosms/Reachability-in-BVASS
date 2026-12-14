import PlanePad
import Executable
namespace AckermannBVASS.Flat

def translate (t : PathTest n) (le : t.dimension ≤ 2) :
    {P : Presburger n // ∀ x, P.holds x ↔ t.holds x} := by
  obtain ⟨d,V,p,q,i,o⟩ := t
  change d ≤ 2 at le
  match d with
  | 0 =>
    have ok : Scheme.zeroRank V = true := List.all_eq_true.mpr (fun _ _ =>
      (effectEq_correct ..).mpr (funext fun j => Fin.elim0 j))
    exact ⟨_,Scheme.eliminate_spec ⟨0,V,p,q,i,o⟩ _ (Scheme.zero_complete V ok (Nat.le_refl _))⟩
  | 1 => exact ⟨_,one V p q i o⟩
  | 2 => exact ⟨_,formula_spec V p q i o⟩
  | k+3 => omega

def tests (L : List (PathTest n)) (h : ∀ t ∈ L, t.dimension ≤ 2) : Presburger n :=
  .all (L.attach.map fun t => (translate t.val (h _ t.property)).val)

theorem tests_spec (L : List (PathTest n)) (h : ∀ t ∈ L, t.dimension ≤ 2) (x : Vec n) :
    (tests L h).holds x ↔ ∀ t ∈ L, t.holds x := by
  rw [tests,Presburger.all_correct]
  constructor
  · intro a t m
    exact (translate t (h t m)).property x |>.mp
      (a _ (List.mem_map.mpr ⟨⟨t,m⟩,List.mem_attach ..,rfl⟩))
  · intro a p m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp m
    exact ((translate _ (h _ t.property)).property x).mpr (a _ t.property)

def nonzero (D : Nat) : Scheme.Nonzero D := by
  intro n P L _ _
  let S := L.filter fun t => decide (t.dimension ≤ 2)
  let R := L.filter fun t => decide (2 < t.dimension)
  have small : ∀ t ∈ S, t.dimension ≤ 2 :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  apply (Joint.Effective.family (P.and (tests S small)) R).rewriteTo
  intro x
  simp only [Family.joint,Presburger.holds,tests_spec,S,R,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨p,l⟩,r⟩
    refine ⟨p,fun t m => ?_⟩
    by_cases le : t.dimension ≤ 2
    · exact l _ ⟨m,le⟩
    exact r _ ⟨m,by omega⟩
  · rintro ⟨p,f⟩
    exact ⟨⟨p,fun t m => f t m.1⟩,fun t m => f t m.1⟩

def engine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  Dimension.engine (nonzero D)
    (SideLayers.useOne (Patterns.branches (Inventory.generate (nonzero D))
      (Executable.make (Scheme.paths (nonzero D))))) d le

def algorithm (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (Scheme.paths (nonzero d))
  split := fun T bin => Reindex.completeSplit (engine d d (Nat.le_refl _) T bin)

theorem correct (d : Nat) (w : List Bool) :
    Pipeline.run (algorithm d) w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _

end AckermannBVASS.Flat
