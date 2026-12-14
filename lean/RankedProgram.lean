import TrimOutput
namespace AckermannBVASS.Patterns
open Reindex Siblings Rank Rows Marks Dimension

def rankedBranches (gen : Generate D) (maker : Make D) : Branches D := by
  intro d le solve _low r q T bin strong leaves cof pair rank lower
  let p := pick solve T pair
  let G := gen le solve T bin strong leaves cof p.val p.property
  let N := network solve strong p.val p.property (cof p.val) G.gen
  let C : Core T r G.H := ⟨bin,leaves,rank,N,G.tour,G.gen⟩
  let A := Inventory.rankedSiblings solve bin strong p.property (cof p.val) rank lower
    (fun p x e => ⟨p,x,leaves p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
    N C.tour (positive N) (boundary solve rank N C.tour bin G.gen leaves lower)
  let R := compileRays C solve lower A.trim (maker le solve C)
  exact finish solve le T bin (Batch.split (Marks.interior R))


end AckermannBVASS.Patterns

namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS

def rankedEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  let solve : Scheme.Nonzero D := fun P L g h =>
    pathsWithClock D P L g (fun t m => (h t m).1)
  Dimension.engine solve
    (SideLayers.useOne (Patterns.rankedBranches (Inventory.generate solve)
      (Executable.make (pathsWithClock D)))) d le

def ranked (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (pathsWithClock d)
  split := fun T bin => Reindex.completeSplit (rankedEngine d d (Nat.le_refl _) T bin)

theorem ranked_correct (d : Nat) (w : List Bool) :
    Pipeline.run (ranked d) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ _

theorem ranked_eq (d : Nat) (w : List Bool) :
    Pipeline.run (ranked d) w = decideWord d w :=
  Bool.eq_iff_iff.mpr ((ranked_correct d w).trans (decideWord_correct d w).symm)

theorem ranked_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (ranked d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation

#guard !(Pipeline.run (ranked 2) [])
#guard !(Pipeline.run (ranked 2) (Encoding.codec.put (1,1,[],0,[0])))
end AckermannBVASS.Joint.Effective.Geometric
