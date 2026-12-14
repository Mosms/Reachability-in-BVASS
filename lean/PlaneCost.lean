import Elementary
import PlaneSolver
namespace AckermannBVASS.Flat
open Planar.Paths LinearBVASS
variable {α : Type} {s n w : α → Nat}

macro "poly_bound" : tactic => 
  `(tactic| repeat' first | assumption | apply LinearBVASS.fixed | apply Elementary.plus | apply Elementary.times)

theorem base_cost (N : Elementary s n) (W : Elementary s w) :
    Elementary s (fun z => IntegerBase.baseBound (n z) (w z)) := by
  unfold IntegerBase.baseBound Sparse.thresh
  dsimp only
  poly_bound

theorem rays_cost (N : Elementary s n) (W : Elementary s w) :
    Elementary s (fun z => RayWords.totalBound (n z) (w z)) := by
  have B := base_cost N W
  have H : Elementary s (fun z => RayWords.H0 (n z) (w z)) := by
    unfold RayWords.H0
    poly_bound
  have R : Elementary s (fun z => RayWords.rayMax (n z) (w z)) := by
    unfold RayWords.rayMax
    poly_bound
  unfold RayWords.totalBound RayWords.fixedBound RayWords.starBound
  poly_bound

theorem scalar_cost (N : Elementary s n) (W : Elementary s w) :
    Elementary s (fun z => ScalarFlat.bound (n z) (w z)) := by
  have P : Elementary s (fun z => ScalarFlat.productSize (n z) (w z)) := by
    unfold ScalarFlat.productSize
    poly_bound
  have T : Elementary s (fun z => ScalarFlat.preSize (n z) (w z)) := by
    unfold ScalarFlat.preSize Residue.localLength
    poly_bound
  unfold ScalarFlat.bound ScalarFlat.cutoff
  poly_bound

theorem arms_cost (N : Elementary s n) (W : Elementary s w) {d : α → Nat}
    (D : Elementary s d) : Elementary s (fun z => TwoArm.twoArmBound (n z) (d z) (w z)) := by
  have H := scalar_cost (N.times D) W
  unfold TwoArm.twoArmBound Corner.writtenBound Corner.actualBound Corner.stripBound
  poly_bound

theorem limit_cost {V : α → OrdinaryVASS 2} (N : Elementary s (fun z => (V z).states))
    (W : Elementary s (fun z => UnaryPrune.W (V z))) :
    Elementary s (fun z => limit (V z)) := by
  have T := rays_cost N W
  have D : Elementary s (fun z => Deep.buffer (V z).states (UnaryPrune.W (V z))) :=
    (T.times W).plus (LinearBVASS.fixed 1)
  have H := arms_cost N W D
  unfold limit PlanarFlat.unitLength
  dsimp only
  poly_bound
end AckermannBVASS.Flat
