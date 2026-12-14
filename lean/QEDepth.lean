import QEPower
namespace AckermannBVASS.QE

def Input (s : Nat) : {n : Nat} → Nat → Presburger n → Prop
  | _, _, .le a b | _, _, .equal a b => (∀ i, (a i).natAbs ≤ s) ∧ b.natAbs ≤ s
  | _, _, .congruent a b m => (∀ i, (a i).natAbs ≤ s) ∧ b.natAbs ≤ s ∧ m ≤ s
  | _, i+1, .and a b | _, i+1, .or a b => Input s i a ∧ Input s i b
  | _, i+1, .not a | _, i+1, .existsNat a => Input s i a
  | _, 0, _ => False

def slope (s i : Nat) := (s+2)^(3^i)
def base (s : Nat) := s + 5 + slope s s + (slope s s)^(slope s s+1)
def limit (s i : Nat) := base s ^ (9^i)

theorem level (s : Nat) (e : i ≤ s) :
    s+2 ≤ slope s i ∧ slope s i ≤ limit s i ∧ 5 ≤ limit s i ∧
    (slope s i)^(slope s i+1) ≤ limit s i := by
  have h : s+2 ≤ slope s i := by
    simpa [slope] using Nat.pow_le_pow_right (show 0 < s+2 by omega)
      (show 1 ≤ 3^i from Nat.pow_pos (by decide))
  have g : slope s i ≤ slope s s := Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by decide) e)
  have t : (slope s i)^(slope s i+1) ≤ (slope s s)^(slope s s+1) :=
    Nat.le_trans (Nat.pow_le_pow_left g _) (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ g))
  have a : base s ≤ limit s i := by
    have p : 0 < base s := by unfold base; omega
    simpa [limit] using Nat.pow_le_pow_right p (show 1 ≤ 9^i from Nat.pow_pos (by decide))
  unfold base at a
  exact ⟨h,by omega,by omega,by omega⟩

theorem rise (s i : Nat) : slope s (i+1) = (slope s i)^3 ∧
    limit s (i+1) = (limit s i)^9 := by
  simp [slope,limit,Nat.pow_succ 3 i,Nat.pow_succ 9 i,Nat.pow_mul]

theorem joined {p q : QuantifierFree n} (a : Controlled B T p) (b : Controlled B T q)
    (l : 2 ≤ B) (t : 5 ≤ T) :
    Controlled (B^3) (T^9) (.and p q) ∧ Controlled (B^3) (T^9) (.or p q) := by
  have f : Bounded B T (.and p q) := by
    intro u m
    rcases List.mem_append.mp (show u ∈ p.atoms ++ q.atoms from m) with h|h
    · exact a.1 u h
    exact b.1 u h
  have g : 2 ≤ T := by omega
  have u := f.up (lift_pow l (by decide : 1 ≤ 3) (one_pow (Nat.le_refl B)))
    (lift_pow g (by decide : 1 ≤ 9) (one_pow (Nat.le_refl T)))
  have h := lift_pow g (by decide : 3 ≤ 9)
    (add_pow g (add_pow g (one_pow a.2) (one_pow b.2))
      (lift_pow g (by decide : 1 ≤ 2) (one_pow (by omega : 1 ≤ T))))
  exact ⟨⟨u,h⟩,⟨u,h⟩⟩

theorem depth (p : Presburger n) (h : Input s i p) (e : i ≤ s) :
    Controlled (slope s i) (limit s i) (solve p) := by
  have ⟨a,b,c,_⟩ := level s e
  induction p generalizing i with
  | le | equal =>
    simp only [Input] at h
    refine ⟨?_,by simpa [solve,length] using (show 1 ≤ limit s i by omega)⟩
    intro v m
    simp [solve,BooleanForm.atoms] at m
    subst v
    exact ⟨show 1 ≤ slope s i by omega,fun j => Nat.le_trans (h.1 j) (by omega),
      Nat.le_trans h.2 (by omega)⟩
  | congruent u v m =>
    simp only [Input] at h
    refine ⟨?_,by simpa [solve,length] using (show 1 ≤ limit s i by omega)⟩
    intro z g
    simp [solve,BooleanForm.atoms] at g
    subst z
    refine ⟨?_,fun j => Nat.le_trans (h.1 j) (by omega),Nat.le_trans h.2.1 (by omega)⟩
    have := h.2.2
    cases m <;> simp [modulus] <;> omega
  | and u v ih jh | or u v ih jh =>
    cases i with
    | zero => simp [Input] at h
    | succ i =>
      rw [Input] at h
      have m : i ≤ s := by omega
      obtain ⟨l,t,r,g⟩ := level s m
      have z := joined (ih h.1 m l t r g) (jh h.2 m l t r g) (by omega) r
      rw [(rise s i).1,(rise s i).2]
      first | exact z.1 | exact z.2
  | not u ih | existsNat u ih =>
    cases i with
    | zero => simp [Input] at h
    | succ i =>
      rw [Input] at h
      have m : i ≤ s := by omega
      obtain ⟨l,t,r,g⟩ := level s m
      have z := ih h m l t r g
      rw [(rise s i).1,(rise s i).2]
      first
      | exact eliminate_step z r (by omega) t g
      | have j := (joined z z (by omega) r).1
        have lt := j.2
        simp only [length] at lt
        exact ⟨fun a h => j.1 a (List.mem_append_left _ h),
          by simp only [solve,length]; omega⟩
end AckermannBVASS.QE
