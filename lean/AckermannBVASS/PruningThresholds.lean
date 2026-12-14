import AckermannBVASS.RecordPaths

namespace AckermannBVASS

structure PruneBounds where
  states : Nat
  loss : Nat
  demand : Nat

namespace PruneBounds

/-- The thresholds are stored from the most permissive bound to the smallest.
    A list at level k contains the bounds for the k unmarked coordinates. -/
def caps (B : PruneBounds) : Nat → List Nat
  | 0 => []
  | k+1 =>
    let prev := B.caps k
    (prev.headD B.demand + B.loss * (B.states * k^k * prev.prod)) :: prev

def threshold (B : PruneBounds) (k : Nat) : Nat := (B.caps k).headD B.demand

def budget (B : PruneBounds) (k : Nat) : Nat := B.states * k^k * (B.caps k).prod

@[simp] theorem threshold_zero (B : PruneBounds) : B.threshold 0 = B.demand := rfl

theorem caps_succ (B : PruneBounds) (k : Nat) : B.caps (k+1) = B.threshold (k+1) :: B.caps k :=
  rfl

theorem threshold_succ (B : PruneBounds) (k : Nat) :
    B.threshold (k+1) = B.threshold k + B.loss * B.budget k := rfl

@[simp] theorem caps_length (B : PruneBounds) (k : Nat) : (B.caps k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [B.caps_succ]; simp [ih]

theorem threshold_mono (B : PruneBounds) {i j : Nat} (le : i ≤ j) :
    B.threshold i ≤ B.threshold j := by
  induction j with
  | zero =>
    have h : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i ≤ j
    · have hj := ih h
      rw [B.threshold_succ]
      omega
    · have h : i = j+1 := by omega
      exact h ▸ Nat.le_refl _

theorem caps_get (B : PruneBounds) (k i : Nat) (hi : i < (B.caps k).length) :
    (B.caps k)[i] = B.threshold (k-i) := by
  induction k generalizing i with
  | zero => simp at hi
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < (B.caps k).length := by simpa using hi
      rw [List.getElem_of_eq (B.caps_succ k),List.getElem_cons_succ]
      simpa using ih i h

theorem demand_le (B : PruneBounds) (k : Nat) : B.demand ≤ B.threshold k :=
  B.threshold_mono (Nat.zero_le k)

theorem caps_prod_one_le (B : PruneBounds) (hB : 1 ≤ B.demand) (k : Nat) :
    1 ≤ (B.caps k).prod := by
  induction k with
  | zero => simp [caps]
  | succ k ih =>
    rw [B.caps_succ,List.prod_cons]
    have h := Nat.le_trans hB (B.demand_le (k+1))
    exact Nat.le_trans (show 1 ≤ 1 * 1 by decide) (Nat.mul_le_mul h ih)

theorem threshold_le_prod (B : PruneBounds) (hB : 1 ≤ B.demand) (k : Nat) :
    B.threshold (k+1) ≤ (B.caps (k+1)).prod := by
  rw [B.caps_succ,List.prod_cons]
  simpa using Nat.mul_le_mul_left (B.threshold (k+1)) (B.caps_prod_one_le hB k)

theorem cumulative_budget_bound (B : PruneBounds) (hW : 1 ≤ B.loss) (k : Nat) :
    ((List.range k).map B.budget).sum ≤ B.threshold k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,B.threshold_succ]
    have h := Nat.mul_le_mul_right (B.budget k) hW
    simp only [Nat.one_mul,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at h ⊢
    omega

private def exponent : Nat → Nat
  | 0 => 0
  | k+1 => 2 * exponent k + 3 + k*k

private theorem exponent_identity (k : Nat) :
    exponent k + (k*k+2*k+6) = 6 * 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [exponent,Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

private theorem le_two_pow (k : Nat) : k ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h := Nat.pow_pos (by decide : 0 < 2) (n := k)
    omega

theorem product_bound (B : PruneBounds) (S : Nat) (hS : 2 ≤ S)
    (hQ : B.states ≤ S) (hW : B.loss ≤ S) (hB : B.demand ≤ S) (hpos : 1 ≤ B.demand)
    (k : Nat) : (B.caps k).prod ≤ S ^ exponent k := by
  induction k with
  | zero => simp [caps,exponent]
  | succ k ih =>
    have sPos : 0 < S := by omega
    have hk : k^k ≤ S^(k*k) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_trans (le_two_pow k) (Nat.pow_le_pow_left hS k)) k
    let p := (B.caps k).prod
    let a := exponent k
    have tBound : B.threshold k ≤ S * p := by
      cases k with
      | zero => simpa [p,caps] using hB
      | succ k =>
        have ht := B.threshold_le_prod hpos k
        have hp : p ≤ S * p := by
          simpa using Nat.mul_le_mul_right p (show 1 ≤ S by omega)
        exact Nat.le_trans ht hp
    have mulBound : B.loss * B.budget k ≤ S^(2+k*k) * p := by
      unfold budget
      change B.loss * (B.states * k^k * p) ≤ _
      rw [Nat.pow_add]
      calc
        B.loss * (B.states * k^k * p) = (B.loss * B.states * k^k) * p := by
          simp only [Nat.mul_assoc]
        _ ≤ (S*S*S^(k*k))*p := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.mul_le_mul hW hQ) hk) (Nat.le_refl p)
        _ = S^2*S^(k*k)*p := by simp [Nat.pow_succ]
    have weak : S ≤ S^(2+k*k) := by
      simpa using Nat.pow_le_pow_right sPos (show 1 ≤ 2+k*k by omega)
    have sumBound : B.threshold (k+1) ≤ S^(3+k*k)*p := by
      rw [B.threshold_succ]
      have hb := Nat.le_trans tBound (Nat.mul_le_mul_right p weak)
      calc
        B.threshold k + B.loss * B.budget k ≤
            S^(2+k*k)*p + S^(2+k*k)*p := Nat.add_le_add hb mulBound
        _ = 2 * (S^(2+k*k)*p) := by omega
        _ ≤ S * (S^(2+k*k)*p) := Nat.mul_le_mul_right _ hS
        _ = S^(3+k*k)*p := by
          have eq : 3+k*k = 1+(2+k*k) := by omega
          rw [eq,Nat.pow_add S 1 _,Nat.pow_one,Nat.mul_assoc]
    rw [B.caps_succ,List.prod_cons]
    change B.threshold (k+1) * p ≤ S ^ exponent (k+1)
    calc
      _ ≤ (S^(3+k*k)*S^a)*S^a := Nat.mul_le_mul (Nat.le_trans sumBound (Nat.mul_le_mul_left _ ih)) ih
      _ = S ^ exponent (k+1) := by
        rw [← Nat.pow_add, ← Nat.pow_add]
        congr 1
        simp only [exponent,a]
        omega

theorem final_threshold_bound (B : PruneBounds) (S d : Nat) (hS : 2 ≤ S)
    (hQ : B.states ≤ S) (hW : B.loss ≤ S) (hB : B.demand ≤ S) (hpos : 1 ≤ B.demand) :
    B.threshold (d+1) ≤ S^(12*2^d) := by
  have h := B.product_bound S hS hQ hW hB hpos (d+1)
  have ex := exponent_identity (d+1)
  rw [Nat.pow_succ] at ex
  exact Nat.le_trans (B.threshold_le_prod hpos d) (Nat.le_trans h
    (Nat.pow_le_pow_right (by omega) (by omega)))

end PruneBounds
end AckermannBVASS
