import GuessWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r : Fin q} {x y : Vec d} {a b : Effect d}
open Spine Relations Invariant Scheme
variable {U : Unary.Input D d q}

variable {W K : Nat}

def segCost (s t : Nat) := 2^guessCount s +
  (1+guessCost s+guessCost s+guessCount s*(t+guardCost s))
def matrices (s t : Nat) := segCost s t + (s+(t+actionCost s s s))
def sparseCost (s t : Nat) := unrollSize s s (matrices s t) s

theorem segments_width (h : SparseSize s t U W K) (le : d ≤ D) (p r : Fin q) :
    Width (segCost s t) (segments U W K le p r) := by
  unfold segments segCost
  apply Width.up (Width.union _ _ (s := 1+guessCost s+guessCost s+guessCount s*(t+guardCost s)) ?_)
  · rw [subsets_len]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (guesses_length h)) _
  intro L m
  have sub := subset_sub m
  have a : D ≤ guessCost s := Nat.le_trans h.ambient (by unfold guessCost; omega)
  apply (guarded_width h sub (path_width (guessed_size h sub) le a p r)).up
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _
    (Nat.le_trans sub.length_le (guesses_length h))) _

theorem sparse_width (h : SparseSize s t U W K) (le : d ≤ D) (p r : Fin q) :
    Width (sparseCost s t) (sparsePaths U W K le p r) := by
  have hd := h.dim
  have hD := h.ambient
  have hq := h.states
  have step (i j) : Width (matrices s t) (openEdges U i j) := by
    apply Width.up _ (Nat.le_add_left ..)
    unfold openEdges
    apply Width.up (Width.union _ _ (s := t+actionCost s s s) ?_)
    · exact Nat.add_le_add_right (Nat.le_trans (List.length_filter_le ..) h.len) _
    intro a m
    have u := (List.mem_filter.mp m).1
    apply ((h.label _ u).action (h.update _ u)).up
    unfold actionCost mergeSize; width_mono
  apply (unroll_width (fun i j => (segments_width h le i j).up (Nat.le_add_right ..)) step q p r).up
  unfold sparseCost unrollSize unitWidth linkSize mergeSize
  width_mono



theorem charge_add {x y u v t : Nat} (a : x ≤ u*t) (b : y ≤ v*t) : x+y ≤ (u+v)*t := by
  rw [Nat.add_mul]; exact Nat.add_le_add a b

theorem charge_mul {c y v t : Nat} (a : y ≤ v*t) : c*y ≤ (c*v)*t := by
  rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ a

theorem charge_one {c t : Nat} (h : 0 < t) : c ≤ c*t := Nat.le_mul_of_pos_right c h

macro "charge_linear" : tactic =>
  `(tactic| repeat' first | assumption | exact charge_one (by assumption) | exact Nat.le_of_eq (Nat.one_mul _).symm | apply charge_add | apply charge_mul)

theorem sparse_linear (s t : Nat) (h : 0 < t) : sparseCost s t ≤ sparseCost s 1*t := by
  unfold sparseCost unrollSize unitWidth matrices segCost
  charge_linear

theorem sparse_elementary : Elementary id (fun s => sparseCost s 1) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold sparseCost unrollSize unitWidth matrices segCost guessCost guessCount guardCost
    linkSize actionCost mergeSize
  elem_nat

end AckermannBVASS.Joint.Effective.Geometric
