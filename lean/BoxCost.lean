import BoxSize
import TreeCost
namespace AckermannBVASS.Small
open LinearBVASS

theorem exp_le (s : Nat) : 2^s ≤ F 2 s := by
  have h := exponential s
  rw [Nat.pow_succ,Nat.mul_succ] at h
  have := Nat.pow_pos (n := s) (by decide : 0 < 2)
  omega

theorem radius_cost (E : EquationSystem n) (rows : E.length ≤ s)
    (lim : ∀ a ∈ E, 2*weight a + 1 ≤ s) : radius E ≤ budget 2 3 s := by
  have g := F_ge_succ 2 s
  have h := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) rows) (exp_le s)
  have u := row_power E (W := F 2 s + 1) (fun a m => Nat.le_trans (lim a m) (by omega))
  exact Nat.le_trans u (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _)
    (by omega : 2 ^ E.length - 1 ≤ F 2 s + 1)) (powerCost _))

theorem box_cost (E : EquationSystem n) (dim : n ≤ s) (rows : E.length ≤ s)
    (lim : ∀ a ∈ E, 2*weight a + 1 ≤ s) :
    (boxVectors (radius E) n).length ≤ budget 2 5 s := by
  let u := budget 2 3 s
  have ge : s ≤ u := grow ..
  have h := Nat.succ_le_succ (radius_cost E rows lim)
  rw [box_length]
  exact Nat.le_trans (Nat.pow_le_pow_left h n) (Nat.le_trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega : n ≤ u+1)) (powerCost u))

theorem square_cost (s : Nat) : s*s ≤ F 2 s := by
  have u := exponential s
  rw [Nat.mul_succ] at u
  have h : s+1 ≤ 2^(s+1) := Nat.le_of_lt Nat.lt_two_pow_self
  have := Nat.mul_le_mul_right s h
  rw [Nat.succ_mul] at this
  omega

theorem comparisons (E : EquationSystem n) (dim : n ≤ s) (rows : E.length ≤ s)
    (lim : ∀ a ∈ E, 2*weight a + 1 ≤ s) :
    let N := (boxVectors (radius E) n).length
    N*N ≤ budget 2 6 s := by
  have le := box_cost E dim rows lim
  dsimp only
  unfold budget
  rw [iterate_succ_right]
  exact Nat.le_trans (square_cost _) (F_arg_mono _ le)
theorem binary_weight (a : AffineTerm n) (dim : n ≤ s)
    (c : a.constant.natAbs ≤ 2^s) (h : ∀ i, (a.coefficients i).natAbs ≤ 2^s) :
    2 * weight a + 1 ≤ budget 2 2 s := by
  have aux (k : Nat) (f : Fin k → Nat) (b : ∀ j, f j ≤ 2^s) :
      (List.ofFn f).sum ≤ k * 2^s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm _ (2^s)]
      exact Nat.add_le_add (b 0) (ih _ (fun i => b i.succ))
  have total : weight a ≤ 2^s*(s+1) := by
    unfold weight
    rw [Nat.mul_comm,Nat.succ_mul,Nat.add_comm _ (2^s)]
    exact Nat.add_le_add c (Nat.le_trans (aux n _ h) (Nat.mul_le_mul_right _ dim))
  have u := exponential s
  rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc] at u
  have k := F_ge_twice 1 (F 2 s)
  have g := F_ge_succ 2 s
  change _ ≤ F 2 (F 2 s)
  change 2*F 2 s+1 ≤ F 2 (F 2 s) at k
  omega

theorem binary_comparisons (E : EquationSystem n) (dim : n ≤ s) (rows : E.length ≤ s)
    (c : ∀ a ∈ E, a.constant.natAbs ≤ 2^s)
    (h : ∀ a ∈ E, ∀ i, (a.coefficients i).natAbs ≤ 2^s) :
    let N := (boxVectors (radius E) n).length
    N*N ≤ budget 2 8 s := by
  exact comparisons (s := budget 2 2 s) E (Nat.le_trans dim (grow 2 2 s)) (Nat.le_trans rows (grow 2 2 s))
    (fun a m => binary_weight a dim (c _ m) (h _ m))

end AckermannBVASS.Small
