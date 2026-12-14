import QELength
namespace AckermannBVASS.QE
variable {T : Nat}

theorem mul_pow (a : x ≤ T^i) (b : y ≤ T^j) : x*y ≤ T^(i+j) := by
  rw [Nat.pow_add]; exact Nat.mul_le_mul a b

theorem add_pow (l : 2 ≤ T) (a : x ≤ T^i) (b : y ≤ T^i) : x+y ≤ T^(i+1) := by
  rw [Nat.pow_succ]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ l)
  rw [Nat.mul_two]; exact Nat.add_le_add a b

theorem one_pow (a : x ≤ T) : x ≤ T^1 := by simpa

theorem lift_pow (l : 2 ≤ T) (e : i ≤ j) (a : x ≤ T^i) : x ≤ T^j :=
  Nat.le_trans a (Nat.pow_le_pow_right (by omega) e)

theorem size_step (lo : 5 ≤ T) (u : M ≤ T) (v : B ≤ T) (w : S ≤ T) :
    1+(M+S*((B*M+1)*2))*(S+5) ≤ T^9 := by
  have l : 2 ≤ T := by omega
  have one := one_pow (show 1 ≤ T by omega)
  have a := add_pow l (mul_pow (one_pow v) (one_pow u)) (lift_pow l (by decide : 1 ≤ 2) one)
  have b := mul_pow (one_pow w) (mul_pow a (one_pow l))
  have c := add_pow l (lift_pow l (by decide : 1 ≤ 5) (one_pow u)) b
  have e := mul_pow c (add_pow l (one_pow w) (one_pow lo))
  exact add_pow l (lift_pow l (by decide : 1 ≤ 8) one) e

theorem coeff_step (l : 2 ≤ T) (u : M ≤ T) (v : B ≤ T) :
    larger B (T+B*M) ≤ T^9 := by
  have a := add_pow l (lift_pow l (by decide : 1 ≤ 2) (one_pow (Nat.le_refl T)))
    (mul_pow (one_pow v) (one_pow u))
  have b := mul_pow (one_pow v) a
  exact lift_pow l (by decide : 5 ≤ 9) (add_pow l b b)

theorem Bounded.up {p : QuantifierFree n} (h : Bounded b c p) (u : b ≤ B) (v : c ≤ C) :
    Bounded B C p := by
  intro a m
  obtain ⟨k,e,t⟩ := h a m
  exact ⟨Nat.le_trans k u,fun i => Nat.le_trans (e i) u,Nat.le_trans t v⟩

def Controlled (B T : Nat) (p : QuantifierFree n) := Bounded B T p ∧ length p ≤ T

theorem eliminate_step {p : QuantifierFree (n+1)} (h : Controlled B T p) (lo : 5 ≤ T)
    (lb : 2 ≤ B) (bt : B ≤ T) (m : B^(B+1) ≤ T) :
    Controlled (B^3) (T^9) (eliminate p) := by
  have pos : 0 < B := by omega
  have u := Nat.le_trans (step_bound h.1 pos) m
  have b := one_pow (Nat.le_refl B)
  exact ⟨(eliminate_bound h.1 pos).up (add_pow lb (mul_pow b b) (mul_pow b b))
    (coeff_step (by omega) u bt),Nat.le_trans (length_bound h.1) (size_step lo u bt h.2)⟩
end AckermannBVASS.QE
