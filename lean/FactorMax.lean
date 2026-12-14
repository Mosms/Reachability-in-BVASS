import SeedLift
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Small LinearBVASS Joint.Effective.Geometric

def bufferMax (s : Nat) := 3*((s+s+1)*s)
def pathLimit (s : Nat) := (2+s+s+(1+s))^(12*2^s)
def returnMax (s : Nat) := returnFactor s s (pathLimit s) s s
def startMax (s : Nat) :=
  s*baseFactor s*(s*(s*(s+s+0)+s*(s*s)))*s+(s+2*0+s)+
    (s*baseFactor s*(s*s)*s+2)*returnMax s
def factorMax (s : Nat) :=
  1+(((s+s+1)*startMax s+1)*((s+s+1)*s)+returnMax s)+(s+startMax s*s)

theorem factor_elem : Elementary id factorMax := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id baseFactor := by unfold baseFactor; elem_nat
  have b : Elementary id pathLimit := by unfold pathLimit; elem_nat
  have c : Elementary id returnMax := by unfold returnMax returnFactor backCost; elem_nat
  have l : Elementary id startMax := by unfold startMax; elem_nat
  unfold factorMax; elem_nat

variable {T : Table D d q} {H : Fin m → Effect d}

theorem buffer_bound {E : Fin q → Fin q → Effect d → Prop} {b : CycleBank E p H w}
    (l : m ≤ s) (v : ∀ i, volume (b.body i) ≤ s) : b.buffer ≤ bufferMax s := by
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (Joint.PlaneRank.sum_map _ _ (n := s) ?_)
  · rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.add_le_add l l))
  intro i _
  exact Nat.le_trans (Nat.le_add_left ..) (v i)

theorem factor_bound_data {sel : Fin n → Fin d} {z : Mark q n} {b : Vec n}
    (g : LiftData sel T b z h) (l : d ≤ s) (u : q ≤ s) (r : n ≤ s) (t : g.count ≤ s)
    (abs : ∀ i j, (g.H i j).natAbs ≤ s) (nw : norm g.w ≤ s)
    (ma : edgeMagnitude g.a ≤ s) (ny : norm g.y ≤ s) (m : g.m ≤ s)
    (per : g.bank.period ≤ s) (buf : g.bank.buffer ≤ s)
    (vol : ∀ i, volume (g.bank.body i) ≤ s) (nb : norm b ≤ s) (rb : R ≤ s) (bb : B ≤ s) :
    g.factor R B ≤ factorMax s := by
  have pw : price g.H ≤ s*baseFactor s := by
    apply Nat.mul_le_mul t
    apply Nat.le_trans (factor_bound abs)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
    apply power_expand _ l (Nat.succ_pos _)
    width_mono
  have e : edgeMagnitude (intVec g.w) ≤ s*s :=
    Nat.le_trans (edge_upper _ (M := s) (fun j => by
      simpa [intVec] using Nat.le_trans (norm_covers g.w j) nw)) (Nat.mul_le_mul_right _ l)
  have a : reverseLimit q B b ≤ pathLimit s := by
    unfold reverseLimit cutoff pathLimit
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) r)))
  let K := returnFactor g.bank.buffer g.m (reverseLimit q B b) d R
  have c : K ≤ returnMax s := by unfold K returnMax returnFactor backCost; width_mono
  have f : linearStart g.bank g.a g.y K ≤ startMax s := by
    unfold linearStart Tail.startAt CycleBank.threshold startMax
    width_mono
  have len : ((List.finRange (g.count+g.count+1)).map fun i => (g.bank.body i).length).sum ≤
      (s+s+1)*s := by
    apply Nat.le_trans (Joint.PlaneRank.sum_map _ _ (n := s) ?_)
    · rw [List.length_finRange]; width_mono
    intro i _
    exact Nat.le_trans (Nat.le_add_right ..) (vol i)
  have kinds : (List.finRange (g.count+g.count+1)).length ≤ s+s+1 := by
    rw [List.length_finRange]; width_mono
  unfold LiftData.factor liftFactor factorMax
  dsimp only
  unfold CycleBank.cost Short.charge
  width_mono
end AckermannBVASS.Inventory
