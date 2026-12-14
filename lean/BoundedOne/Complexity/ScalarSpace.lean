import BoundedOne.Complexity.Search.SearchSpace

namespace BoundedOne.ScalarSpace
open Pebble SearchSpace

def scalarBits (g : Scalar) := g.bound.log2+1
def registerCount (g : Scalar) := min g.count (registerBudget g.caps.length (scalarBits g))

theorem count_bits (g : Scalar) :
    (g.count+1).log2+1 ≤ g.caps.length+scalarBits g+2 := by
  have hb : g.bound+1 ≤ 2^scalarBits g := by
    by_cases h : g.bound = 0
    · simp [scalarBits,h]
    · exact (Nat.log2_lt h).mp (by simp [scalarBits])
  have hq : g.caps.length+1 ≤ 2^(g.caps.length+1) :=
    Nat.le_of_lt Nat.lt_two_pow_self
  have h := Nat.mul_le_mul hq hb
  rw [← Nat.pow_add] at h
  have size : g.count+1 ≤ (g.caps.length+1)*(g.bound+1) := by
    unfold Scalar.count
    rw [Nat.add_mul]
    omega
  have both := Nat.le_trans size h
  have larger : g.count+1 < 2^((g.caps.length+1+scalarBits g)+1) :=
    Nat.lt_of_le_of_lt both (Nat.pow_lt_pow_right (by decide) (by omega))
  have log := (Nat.log2_lt (by omega : g.count+1 ≠ 0)).mpr larger
  omega

def measuredScalar (g : Scalar) (target : Nat × Nat) (scratch : Nat) : Bool × Nat :=
  let n := g.count
  let k := registerCount g
  let boards := boardCount n k
  let t := target.1 * (g.bound+1) + target.2
  let run := measured (boardEdge g.rules n k t) (frameBits n k) scratch (boards.log2+1)
    ⟨0,by omega⟩ ⟨boards,by omega⟩
  (g.valid target && run.1,run.2)

theorem measuredScalar_exact (g : Scalar) (target : Nat × Nat) (scratch : Nat) :
    (measuredScalar g target scratch).1 = decideScalar g target := by
  simp [measuredScalar,measured_exact,decideScalar,decideWith,registerCount,scalarBits]

theorem polynomial_frames (g : Scalar) (target : Nat × Nat) (n scratch : Nat)
    (states : g.caps.length ≤ n) (caps : scalarBits g ≤ n) :
    (measuredScalar g target scratch).2 ≤ 6*(16*(2*n+1)^2*(2*n+2)+2)^2+scratch := by
  let k := registerCount g
  have hk : k ≤ 16*(2*n+1)^2 := by
    apply Nat.le_trans (Nat.min_le_right ..)
    unfold registerBudget
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
  have hc : (g.count+1).log2+1 ≤ 2*n+2 :=
    Nat.le_trans (count_bits g) (by omega)
  have product := Nat.mul_le_mul hk hc
  have hw : wordBits g.count k+1 ≤ 16*(2*n+1)^2*(2*n+2)+2 := by
    unfold wordBits
    omega
  apply Nat.le_trans (registerSearchSpace g.rules g.count k _ scratch _ _)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw 2)) _

end BoundedOne.ScalarSpace
