import StackCost
namespace LinearBVASS
open AckermannBVASS

theorem exponential (n : Nat) : 2^(n+1)*(n+1) ≤ F 2 n + 1 := by
  have aux (m : Nat) : 2^m*(n+1) ≤ iterate (F 1) m n + 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,iterate_succ_right]
      have := F_ge_twice 0 (iterate (F 1) m n)
      change 2 * iterate (F 1) m n + 1 ≤ F 1 (iterate (F 1) m n) at this
      omega
  exact aux (n+1)

theorem powerCost (u : Nat) : (u+1)^(u+1) ≤ budget 2 2 u := by
  have h : u+1 ≤ 2^(u+1) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have sq := Nat.le_trans (Nat.mul_le_mul_right (u+1) h) (exponential u)
  have base := Nat.pow_le_pow_left h (u+1)
  rw [← Nat.pow_mul] at base
  have upper := Nat.le_trans base (Nat.pow_le_pow_right (by decide : 0 < 2) sq)
  have more := exponential (F 2 u)
  rw [Nat.mul_succ] at more
  have pos : 0 < 2^(F 2 u+1)*F 2 u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.lt_of_lt_of_le (by omega) (F_ge_succ 2 _))
  change _ ≤ F 2 (F 2 u)
  omega

/-- Each node charges local work and the sum of all child costs.
    Siblings may reduce different atoms and use different resources. -/
inductive Expansion (a m : Nat) : List Nat → Nat → Nat → Prop where
  | node (cost : List Nat) (y : Nat) (next : ∀ z ∈ cost, List Nat) :
      x < y → y ≤ budget 2 a x → cost.length ≤ y → t ≤ y + cost.sum →
      (∀ z, ∀ h : z ∈ cost, ∃ U V W r, L = U ++ r :: W ∧ 3 ≤ r ∧ r ≤ m+2 ∧
        (∀ j ∈ V, j < r) ∧ next z h = U ++ V ++ W ∧ (next z h).length ≤ y) →
      (∀ z, ∀ h : z ∈ cost, Expansion a m (next z h) y z) → Expansion a m L x t

theorem sumCost (L : List Nat) (h : ∀ z ∈ L, z ≤ b) : L.sum ≤ L.length*b := by
  induction L with
  | nil => simp
  | cons v L ih =>
    rw [List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ b]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun z hz => h _ (List.mem_cons_of_mem _ hz)))

theorem Expansion.total (e : Expansion a m L x t) (bound : charge a (counts L m) x ≤ u) :
    t ≤ (u+1)^(u-x+1) := by
  induction e with
  | @node x t L cost y next lt step len used sub _ ih =>
    have yu := Nat.le_trans step (Nat.le_trans (reserve ..) bound)
    let B := (u+1)^(u-y+1)
    have each : ∀ z ∈ cost, z ≤ B := by
      intro z hz
      obtain ⟨U,V,W,r,eq,lo,hi,lower,ident,fit⟩ := sub z hz
      subst L
      have recBound := ih z hz
      rw [ident] at recBound fit
      exact recBound (Nat.le_trans (spend (replacement U W lo hi lower)
        (by rw [size,size]) step (fits _ fit)) bound)
    have big : u+1 ≤ B := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos u) (by omega : 1 ≤ u-y+1)
    calc
      t ≤ y + cost.sum := used
      _ ≤ B + u*B := Nat.add_le_add (by omega) (Nat.le_trans (sumCost cost each)
        (Nat.mul_le_mul_right _ (by omega)))
      _ = (u+1)^(u-y+1+1) := by rw [Nat.pow_succ,Nat.mul_comm _ (u+1),Nat.succ_mul,Nat.add_comm]
      _ ≤ _ := Nat.pow_le_pow_right (Nat.succ_pos u) (by omega)

theorem Expansion.bound (e : Expansion a (R-2) L x t) (fit : L.length ≤ x) :
    t ≤ budget (max 2 R) (a+2) x := by
  let u := budget (max 2 R) a x
  have h : charge a (counts L (R-2)) x ≤ u := by
    have h := charge_bound a _ (fits (R-2) fit)
    rwa [size,show 2+(R-2) = max 2 R by omega] at h
  unfold budget
  rw [iterate_add]
  exact Nat.le_trans (e.total h) (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos u)
    (by omega : u-x+1 ≤ u+1)) (Nat.le_trans (powerCost u)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
end LinearBVASS
