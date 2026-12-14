import LiftThreshold
import LoopGrowth
namespace AckermannBVASS.Tail
open Rows Siblings Inventory

variable {sel : Fin n → Fin d} {T : Table D d q} {b z : Vec n} {p : Fin q}
    {H : Fin m → Effect d} {w y : Vec d} {a : Effect d}
    {u : List (Effect d)} {x : Vec n}

def linearStart (bank : CycleBank (short T h) p H (intVec w)) (a : Effect d)
    (y : Vec d) (B : Nat) :=
  startAt bank a y 0 + (Small.price H * (d*d) * bank.period + 2) * B

def liftFactor (bank : CycleBank (short T h) p H (intVec w)) (a : Effect d)
    (y : Vec d) (B : Nat) :=
  let r := linearStart bank a y B
  1 + (bank.cost r + B) + (edgeMagnitude a + r * norm w)

theorem linear_add (b : Nat) (l : t ≤ r*(s+1)) : b+t ≤ (b+r)*(s+1) := by
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) l

theorem linear_cost (bank : CycleBank (short T h) p H (intVec w)) (l : k ≤ r*(s+1)) :
    bank.cost k ≤ bank.cost r * (s+1) := by
  unfold CycleBank.cost Short.charge
  rw [Nat.mul_right_comm _ _ (s+1)]
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul,Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ l) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

theorem affine_lift (g : Data sel T b p H w) (charge : coset T p H a)
    (eq : mask sel a = intVec z) (bank : CycleBank (short T h) p H (intVec w))
    (run : Height.small (system T) h p y) (large : ∀ j, bank.buffer ≤ y j)
    (path : EffectWalk (short T h) p p u)
    (tr : Trace (intVec x) (u.map (mask sel)) (intVec z))
    (high : ∀ j, bank.buffer ≤ x j)
    (height : h ≤ s+1) (weight : wordMagnitude u ≤ B*(s+1)) (length : u.length ≤ B*(s+1)) :
    let c := liftFactor bank a y B
    ∃ t, Height.small (system T) (c*(s+1)) p t ∧ norm t ≤ c*(s+1) ∧ project sel t = z := by
  let k := startAt bank a y (wordMagnitude u)
  let r := linearStart bank a y B
  have l : k ≤ r*(s+1) := by
    unfold k r linearStart
    rw [start_affine bank a y (wordMagnitude u)]
    apply linear_add
    rw [Nat.mul_assoc _ B (s+1)]
    exact Nat.mul_le_mul_left _ weight
  obtain ⟨t,proj,_,m,_,v⟩ := short_positive g charge eq bank run large path tr high
    (Nat.le_refl k)
  have c := linear_cost bank l
  have e : edgeMagnitude a + k * norm w ≤ (edgeMagnitude a + r * norm w)*(s+1) := by
    apply linear_add
    rw [Nat.mul_right_comm r]
    exact Nat.mul_le_mul_right _ l
  refine ⟨t,small_up v ?_,Nat.le_trans m ?_,proj⟩
  · change h + (bank.cost k + u.length) ≤ (1+(bank.cost r+B)+(edgeMagnitude a+r*norm w))*(s+1)
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega
  exact Nat.le_trans e (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
end AckermannBVASS.Tail
