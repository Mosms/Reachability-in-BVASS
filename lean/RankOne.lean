import RayFormula
namespace AckermannBVASS.SideLayers
open Rows Rank Residue Dimension Relations Siblings Trees

def one (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D) : BranchAt D d 1 := by
  intro q T bin strong _ cof _ rank
  let F := bank solve 0 strong rank bin cof
  let M := ((List.finRange q).map fun p => (F p).bound).sum
  let A : Sets D (d+1) q := fun p => (F p).form
  refine ⟨layer T solve le A ((box q (d+1) M).length + 1),
    complete T solve le A bin (fun p => (F p).safe) _ ?_⟩
  intro p x s hx no
  exact (box_mem _).mpr fun j => Nat.le_trans ((F p).rest s x hx no j)
    (summand (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩))

def useOne (B : Branches D) : Branches D := by
  intro d le solve low r
  cases r with
  | zero =>
    intro q T bin strong leaves cof pair rank _
    exact one solve le T bin strong leaves cof pair rank
  | succ r => exact B le solve low (r+1)

end AckermannBVASS.SideLayers

namespace LinearBVASS
open AckermannBVASS

noncomputable def rankPipeline (d : Nat) :=
  Dimension.pipeline (Joint.nonzero d) (SideLayers.useOne
    (Patterns.branches (Inventory.generate (Joint.nonzero d))
      (LabelWord.make (Scheme.paths (Joint.nonzero d)))))

theorem rank_correct (d : Nat) (w : List Bool) :
    Pipeline.run (rankPipeline d) w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _

theorem rank_pipeline_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (rankPipeline d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation
end LinearBVASS
