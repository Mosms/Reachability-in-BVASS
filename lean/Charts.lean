import DualBasis
namespace AckermannBVASS.Charts
open Slack Relations
open Eliminate
variable (H : Fin m → Effect d) (a : Effect d) (y : Vec d)

def filterRows : Presburger d :=
  Presburger.all ((DualBasis.rows H).map fun h =>
    .le (fun j => -h.val j) 0)

def above : Presburger d :=
  Presburger.all ((List.finRange d).map fun j => .le (fun i => -(coordinateRow j i)) (y j))

theorem eval (g : Effect d) (c : Int) (x : Vec d) :
    affine (fun j => -g j) c x = c - dot g (intVec x) := by
  have eq : (fun j => -g j) = (fun j => (-1 : Int) * g j) := by funext j; simp
  change c + dot _ (intVec x) = _
  rw [eq,dot_mul,Int.neg_one_mul,Int.sub_eq_add_neg]

theorem above_spec (x : Vec d) : (above y).holds x ↔ dominates x y := by
  have unit (j : Fin d) : dot (coordinateRow j) (intVec x) = (x j : Int) := by
    have h := affine_coordinateRow j 0 x
    simpa [affine,dot,weightedEffect,intVec] using h
  simp only [above,Presburger.all_correct,List.forall_mem_map,List.mem_finRange,forall_const,
    Presburger.holds,eval,unit,dominates]
  apply forall_congr'
  intro j
  omega

end AckermannBVASS.Charts
