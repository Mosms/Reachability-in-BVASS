import SeedWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

structure RayResource (s : Nat) (sel : Fin n → Fin d) (T : Table D d q)
    (p : Fin q) (H : Fin m → Effect d) (a w : Vec d) (b : Vec n) where
  dim : d ≤ s
  arity : m ≤ s
  size : ∀ i j, (H i j).natAbs ≤ s
  step : norm w ≤ s
  bank : CycleBank (short T s) p H (intVec w)
  period : bank.period ≤ s
  buffer : bank.buffer ≤ s
  volume : ∀ i, Inventory.volume (bank.body i) ≤ s
  y : Vec d
  run : Height.small (system T) s p y
  big : ∀ j, bank.buffer ≤ y j
  normY : norm y ≤ s
  x : Vec n
  u : List (Effect d)
  path : EffectWalk (short T s) p p u
  tr : AckermannBVASS.Trace (intVec x) (u.map (Tail.mask sel)) (intVec (project sel a))
  high : ∀ j, bank.buffer ≤ x j
  weight : wordMagnitude u ≤ s
  length : u.length ≤ s
  data : Tail.Data sel T b p H w
  cos : Tail.coset T p H (intVec a)

variable (R : RayResource s sel T p H a w b)

def rayLimit (s : Nat) :=
  s*baseFactor s*(s*(s*(s+s+s)+s*(s*s)))*s+(s+2*s+s)

def rayCost (s k : Nat) := ((s+s+1)*k+1)*((s+s+1)*s)

def rayFactor (s : Nat) := rayLimit s+(s+(rayCost s (rayLimit s)+s))

theorem ray_factor : Elementary id rayFactor := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have u : Elementary id baseFactor := by unfold baseFactor; elem_nat
  have y : Elementary id rayLimit := by unfold rayLimit; elem_nat
  unfold rayFactor rayCost; elem_nat

theorem ray_cost (k : Nat) : R.bank.cost k ≤ rayCost s k := by
  have l := R.arity
  have len : ((List.finRange (m+m+1)).map fun i => (R.bank.body i).length).sum ≤
      (s+s+1)*s := by
    apply Nat.le_trans (PlaneRank.sum_map _ _ (n := s) ?_)
    · rw [List.length_finRange]; width_mono
    intro i _
    exact Nat.le_trans (Nat.le_add_right ..) (R.volume i)
  have kinds : (List.finRange (m+m+1)).length ≤ s+s+1 := by
    rw [List.length_finRange]; width_mono
  unfold CycleBank.cost Short.charge rayCost
  width_mono

theorem ray_limit : Tail.startAt R.bank (intVec a) R.y (wordMagnitude R.u) ≤ rayLimit s*(norm a+1) := by
  have ds := R.dim
  have ms := R.arity
  have pw : price H ≤ s*baseFactor s := by
    apply Nat.mul_le_mul ms
    apply Nat.le_trans (factor_bound R.size)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ds)
    apply power_expand _ ds (Nat.succ_pos _)
    width_mono
  have e : edgeMagnitude (intVec w) ≤ s*s :=
    Nat.le_trans (edge_upper _ (M := s) (fun j => by
      simpa [intVec] using Nat.le_trans (norm_covers w j) R.step)) (Nat.mul_le_mul_right _ ds)
  have av : edgeMagnitude (intVec a) ≤ s*(norm a+1) :=
    Nat.le_trans (edge_upper _ (M := norm a) (fun j => by simpa [intVec] using norm_covers a j))
      (Nat.mul_le_mul ds (Nat.le_succ _))
  have z (u : Nat) (l : u ≤ s) : u ≤ s*(norm a+1) :=
    Nat.le_trans l (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have mag := z _ R.weight
  have ny := z _ R.normY
  have per := R.period
  have buf := z _ R.buffer
  have we : R.bank.period * edgeMagnitude (intVec w) ≤ s*(s*s)*(norm a+1) :=
    Nat.le_trans (Nat.mul_le_mul per e) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold Tail.startAt CycleBank.threshold rayLimit
  rw [Nat.add_mul,Nat.mul_right_comm _ s (norm a+1),Nat.mul_assoc _ _ (norm a+1),
      Nat.mul_assoc _ _ (norm a+1),Nat.add_mul _ _ (norm a+1),
      Nat.mul_assoc s _ (norm a+1),Nat.add_mul _ s (norm a+1),Nat.add_mul s s (norm a+1),
      Nat.add_mul _ s (norm a+1),Nat.add_mul s _ (norm a+1),Nat.mul_assoc 2]
  width_mono
end AckermannBVASS.Joint.Effective.Geometric
