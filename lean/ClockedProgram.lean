import BudgetedPaths
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS

def clockedEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  let solve : Scheme.Nonzero D := fun P L g h =>
    pathsWithClock D P L g (fun t m => (h t m).1)
  Dimension.engine solve
    (SideLayers.useOne (Patterns.branches (Inventory.generate solve)
      (Executable.make (pathsWithClock D)))) d le

def clocked (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (pathsWithClock d)
  split := fun T bin => Reindex.completeSplit (clockedEngine d d (Nat.le_refl _) T bin)

theorem clocked_correct (d : Nat) (w : List Bool) :
    Pipeline.run (clocked d) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ _

theorem clocked_eq (d : Nat) (w : List Bool) :
    Pipeline.run (clocked d) w = decideWord d w :=
  Bool.eq_iff_iff.mpr ((clocked_correct d w).trans (decideWord_correct d w).symm)

theorem clocked_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (clocked d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation

#guard !(Pipeline.run (clocked 2) [])
#guard !(Pipeline.run (clocked 2) (Encoding.codec.put (1,1,[],0,[0])))
#guard !(solveAt [] (.all [] : Presburger 0)
  (enough_paths 0 _ [] (by simp))).colours.isEmpty
#guard (solveAt [] (.not (.all []) : Presburger 0)
  (enough_paths 0 _ [] (by simp))).colours.isEmpty
end AckermannBVASS.Joint.Effective.Geometric

