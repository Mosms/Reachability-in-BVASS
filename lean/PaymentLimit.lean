import SpineSearch
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory Executable
variable {T : Table D d q} {solve : Unary.Solver D d} {p r : Fin q} {w : List (Effect d)}

variable {H : Fin m → Effect d} {a b : Effect d}

def depositCount (s : Nat) := s*(s*baseFactor s*(s*(s+s*s))*s+1)
def depositSearch (s : Nat) :=
  s+depositCount s+rayCost s (depositCount s)+
    (s+depositCount s*s+rayCost s (depositCount s)*s+s)
def depositTotal (s : Nat) := depositSearch s+depositSearch s*(s*(s+depositSearch s))

theorem deposit_elem : Elementary id depositTotal := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id baseFactor := by unfold baseFactor; elem_nat
  have b : Elementary id depositCount := by unfold depositCount; elem_nat
  have c : Elementary id depositSearch := by unfold depositSearch rayCost; elem_nat
  unfold depositTotal; elem_nat

theorem scale_sum_bound (g : edgeMagnitude a ≤ s) (f : edgeMagnitude b ≤ s)
    (h : n ≤ N) (j : Fin d) : addEffect b (scaleEffect n a) j ≤ ((s+N*s : Nat) : Int) := by
  have x := Nat.le_trans (edge_abs_le a j) g
  have y := Nat.le_trans (edge_abs_le b j) f
  have l := Nat.mul_le_mul h x
  have v : (scaleEffect n a j).natAbs ≤ N*s := by
    simp only [scaleEffect,Int.natAbs_mul,Int.natAbs_natCast]; exact l
  unfold addEffect; omega

theorem bank_charge {bank : CycleBank (short T k) p H a} (ms : m ≤ s)
    (vol : ∀ i, volume (bank.body i) ≤ s) (l : n ≤ N) : bank.cost n ≤ rayCost s N := by
  have len : ((List.finRange (m+m+1)).map fun i => (bank.body i).length).sum ≤
      (s+s+1)*s := by
    apply Nat.le_trans (PlaneRank.sum_map _ _ (n := s) ?_)
    · rw [List.length_finRange]; width_mono
    intro i _
    exact Nat.le_trans (Nat.le_add_right ..) (vol i)
  have kinds : (List.finRange (m+m+1)).length ≤ s+s+1 := by
    rw [List.length_finRange]; width_mono
  unfold CycleBank.cost Short.charge rayCost
  width_mono

theorem bank_payment (ht : TableSize s T) (bank : CycleBank (short T k) p H a)
    (ks : k ≤ s) (ms : m ≤ s) (mag : ∀ i j, (H i j).natAbs ≤ s)
    (per : bank.period ≤ s) (vol : ∀ i, volume (bank.body i) ≤ s)
    (g : edgeMagnitude a ≤ s) (f : edgeMagnitude b ≤ s)
    (pos : 0 < m₀) (ls : m₀ ≤ s) (tail : TailEffect (Tail.edge T) p H a)
    (strict : Eliminate.Strict H a) (lat : InEffectLattice H b) (solve : Unary.Solver D d) :
    let P := payment solve a b m₀ pos tail lat
    P.k ≤ depositTotal s ∧ P.n ≤ depositTotal s ∧ wordMagnitude P.word ≤ depositTotal s := by
  have ds := ht.dim
  have pw : Small.price H ≤ s*baseFactor s := by
    apply Nat.mul_le_mul ms
    apply Nat.le_trans (Small.factor_bound mag)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ds)
    apply power_expand _ ds (Nat.succ_pos _)
    width_mono
  let n := m₀*(bank.threshold (edgeMagnitude b)+1)
  have hi : bank.threshold (edgeMagnitude b)+1 ≤ n := Nat.le_mul_of_pos_left _ pos
  have lo : n ≤ depositCount s := by unfold n depositCount CycleBank.threshold; width_mono
  obtain ⟨w,len,path,eff⟩ := short_offset bank strict.1.to_signed lat (k := n) (by omega)
  have wl := Nat.le_trans len (bank_charge ms vol lo)
  have cost := Nat.mul_le_mul_right s wl
  have path' : EffectWalk (Executable.graph solve T (depositSearch s)).edge p p w := by
    apply graph_walk ht path (b := s+depositCount s*s)
    · rw [eff]; exact scale_sum_bound g f lo
    · unfold depositSearch; omega
    unfold depositSearch; omega
  obtain ⟨i,j,u⟩ := payment_hit ht pos tail lat path' eff (by omega) (Nat.dvd_mul_right ..)
    (by unfold depositSearch; omega) (by unfold depositSearch; omega)
  exact ⟨Nat.le_trans i (Nat.le_add_right ..),Nat.le_trans j (Nat.le_add_right ..),
    Nat.le_trans u (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ds)) (Nat.le_add_left ..))⟩
end AckermannBVASS.Joint.Effective.Geometric
