import ReturnCost
import SpineHeight

namespace AckermannBVASS.Tail
open Rows Siblings Inventory

variable {sel : Fin n → Fin d} {T : Table D d q} {b z : Vec n} {p : Fin q}
    {H : Fin m → Effect d} {w y : Vec d} {a : Effect d}

structure Routes (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) (p : Fin q)
    (h m : Nat) : Prop where
  conn : ∀ r, ∃ v, EffectWalk (short T h) p r v ∧ v.length ≤ m ∧
    wordMagnitude v ≤ m ∧ wordMagnitude (v.map (mask sel)) ≤ m
  neg : ∀ r, SmallNegative sel (short T h) b r m

theorem enlarge (le : h ≤ s) (path : EffectWalk (short T h) p r u) :
    EffectWalk (short T s) p r u := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons (weaken le e) ih

def higher (bank : CycleBank (short T h) p H (intVec w)) (le : h ≤ s) :
    CycleBank (short T s) p H (intVec w) :=
  ⟨bank.period,bank.positive,bank.body,fun i => enlarge le (bank.closed i),bank.exactEffect⟩

def returnFactor (B m l d R : Nat) := backCost B m + l + l*(d*(R+1))

theorem close_small (g : Routes sel T b p h m) (le : h ≤ s)
    (path : EffectWalk (short T s) r p u)
    (tr : Trace (intVec x) (u.map (mask sel)) (intVec z)) (dom : dominates x b)
    (len : u.length ≤ l) (mag : wordMagnitude u ≤ l*(d*(R+s))) (B : Nat) :
    let a := returnFactor B m l d R
    ∃ y v, (∀ j, B ≤ y j) ∧ EffectWalk (short T s) p p v ∧
      Trace (intVec y) (v.map (mask sel)) (intVec z) ∧
      v.length ≤ a*(s+1) ∧ wordMagnitude v ≤ a*(s+1) := by
  obtain ⟨y,v,big,t,e,f,lm⟩ := return_small (g.conn r) (g.neg r) x dom B
  have j : R+s ≤ (R+1)*(s+1) := by rw [Nat.succ_mul,Nat.mul_succ]; omega
  have k := Nat.le_trans mag (Nat.mul_le_mul_left l (Nat.mul_le_mul_left d j))
  rw [← Nat.mul_assoc d,← Nat.mul_assoc l] at k
  have h₁ : backCost B m + l ≤ (backCost B m + l)*(s+1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine ⟨y,v++u,big,(enlarge le t).append path,by rw [List.map_append]; exact e.append tr,?_,?_⟩
  · rw [List.length_append,returnFactor,Nat.add_mul]; omega
  rw [wordMagnitude_append,returnFactor,Nat.add_mul]; omega
end AckermannBVASS.Tail
