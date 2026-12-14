import PreserveEngine
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS

def preservedEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  let solve : Scheme.Nonzero D := fun P L g h =>
    pathsWithClock D P L g (fun t m => (h t m).1)
  fun T bin => Preserve.engine solve
    (SideLayers.useOne (Patterns.rankedBranches (Inventory.generate solve)
      (Executable.make (pathsWithClock D)))) d le d T bin (Dimension.ambient T)

def preserved (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (pathsWithClock d)
  split := fun T bin => Reindex.completeSplit (preservedEngine d d (Nat.le_refl _) T bin)

theorem preserved_correct (d : Nat) (w : List Bool) :
    Pipeline.run (preserved d) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ _

theorem preserved_eq (d : Nat) (w : List Bool) :
    Pipeline.run (preserved d) w = decideWord d w :=
  Bool.eq_iff_iff.mpr ((preserved_correct d w).trans (decideWord_correct d w).symm)

theorem preserved_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (preserved d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation

#guard !(Pipeline.run (preserved 2) [])
#guard !(Pipeline.run (preserved 2) (Encoding.codec.put (1,1,[],0,[0])))
end AckermannBVASS.Joint.Effective.Geometric


