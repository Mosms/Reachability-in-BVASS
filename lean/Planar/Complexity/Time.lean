import Planar.Complexity.Input
import BoundedOne.Complexity.Turing

namespace Planar.Time

open BoundedOne.Turing

/-- Deterministic multitape EXPTIME with a read-only binary input tape. -/
def EXPTIME (L : Language) : Prop :=
  ∃ (M : Machine) (c d : Nat), ∀ w, ∃ n b,
    n ≤ 2^(c*(w.length+1)^d) ∧ result M w n = some b ∧ (b=true ↔ L w)

/-- The statement of the article's machine-level upper bound. -/
def pointUpperBound : Prop := EXPTIME Input.language

/-- The size of an exact argument after a strict descent in the condensation graph. -/
theorem descent_bound (v : Nat → Nat) (a k : Nat)
    (step : ∀ i < k, v (i+1) ≤ a*(v i+1)) :
    v k+1 ≤ (a+1)^k*(v 0+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := ih (fun i hi => step i (by omega))
    calc
      v (k+1)+1 ≤ a*(v k+1)+1 := by have := step k (by omega); omega
      _ ≤ (a+1)*(v k+1) := by rw [Nat.add_mul]; simp
      _ ≤ (a+1)*((a+1)^k*(v 0+1)) := Nat.mul_le_mul_left _ prev
      _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- A depth-k recursive procedure with at most e children and e local steps per call. -/
def treeCost (e : Nat) : Nat → Nat
  | 0 => e
  | k+1 => e+e*treeCost e k

theorem treeCost_le (e k : Nat) : treeCost e k+1 ≤ (e+1)^(k+1) := by
  induction k with
  | zero => simp [treeCost]
  | succ k ih =>
    calc
      treeCost e (k+1)+1 ≤ (treeCost e k+1)*(e+1) := by
        simp [treeCost,Nat.add_mul,Nat.mul_add,Nat.mul_comm]; omega
      _ ≤ _ := by rw [Nat.pow_succ _ (k+1)]; exact Nat.mul_le_mul_right _ ih

theorem exponential_composition (work depth p : Nat) (h : work+1 ≤ 2^p) :
    treeCost work depth+1 ≤ 2^(p*(depth+1)) := by
  exact Nat.le_trans (treeCost_le ..) (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left h _)

end Planar.Time
