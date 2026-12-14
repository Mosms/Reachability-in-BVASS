import EntryPlan
namespace AckermannBVASS.Executable
open Rank Rows Dimension Marks Patterns LabelWord
variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {p : Fin q} {s : Unary.Solver D d}

def pattern (paths : Family.Paths D) (g : Guide T) (R : Ray C s p) : Pattern C s p R := by
  let L := bundles R paths
  let K := (L.map fun B => (plan g R B).height).sum
  refine ⟨K,?_⟩
  intro k le Z small safe
  have fit (B) (mem : B ∈ L) : (plan g R B).height ≤ k :=
    Nat.le_trans (Siblings.summand (List.mem_map.mpr ⟨B,mem,rfl⟩)) le
  let f := fun a : {B // B ∈ L} => (plan g R a.val).build k (fit _ a.property) Z small safe
  refine ⟨L.attach.map (fun a => (f a).val),?_⟩
  intro i x t u rt vt ht layout _ dom hi
  obtain ⟨B,mem,ok⟩ := record R paths rt vt ht layout hi
  let a : {B // B ∈ L} := ⟨B,mem⟩
  exact ⟨_,List.mem_map.mpr ⟨a,List.mem_attach ..,rfl⟩,(f a).property t u x ok dom⟩

def make (paths : Family.Paths D) : Patterns.Make D :=
  fun _ s C => patternAt paths s C
where
  patternAt {d q r m} {T : Table D d q} {H : Fin m → Effect d}
      (f : Family.Paths D) (s : Unary.Solver D d) (C : Core T r H) : Patterns.Schedule C s :=
    let g := guide C s
    fun _ R => pattern f g R

def engine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  Dimension.engine (Joint.Effective.nonzero D)
    (SideLayers.useOne (Patterns.branches (Inventory.generate (Joint.Effective.nonzero D))
      (make (Joint.Effective.paths D)))) d le

end AckermannBVASS.Executable

namespace LinearBVASS
open AckermannBVASS

def executable (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (Joint.Effective.paths d)
  split := fun T bin => Reindex.completeSplit (Executable.engine d d (Nat.le_refl _) T bin)

def decideWord (d : Nat) (w : List Bool) : Bool := Pipeline.run (executable d) w

theorem decideWord_correct (d : Nat) (w : List Bool) :
    decideWord d w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _

theorem executable_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (executable d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation

end LinearBVASS
