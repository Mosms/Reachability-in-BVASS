import PositiveTail

namespace AckermannBVASS.Tail
open Rows Siblings

variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n} {p r : Fin q}

variable {E : Fin q → Fin q → Effect d → Prop}
def SmallNegative (sel : Fin n → Fin d) (E : Fin q → Fin q → Effect d → Prop)
    (b : Vec n) (r : Fin q) (m : Nat) :=
  ∃ u, EffectWalk E r r u ∧ (∀ j, wordEffect (u.map (mask sel)) j < 0) ∧
    (∀ j, wordMagnitude u ≤ b j) ∧ u.length ≤ m ∧ wordMagnitude u ≤ m

theorem repeat_small (neg : SmallNegative sel E b r m) (x : Vec n) (le : dominates x b) (k : Nat) :
    ∃ y u, (∀ j, x j + k ≤ y j) ∧ EffectWalk E r r u ∧
      Trace (intVec y) (u.map (mask sel)) (intVec x) ∧
      u.length ≤ k*m ∧ wordMagnitude u ≤ k*m := by
  induction k with
  | zero => exact ⟨x,[],fun _ => Nat.le_refl _,.nil,.nil (fun _ => Int.natCast_nonneg _),Nat.zero_le _,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨y,u,hi,loop,tr,len,mag⟩ := ih
    obtain ⟨v,walk,down,large,l,g⟩ := neg
    let a := wordEffect (v.map (mask sel))
    let z : Vec n := fun i => ((y i : Int) - a i).toNat
    have eq (j : Fin n) : intVec z j = (y j : Int) - a j := by
      have lt : a j < 0 := down j
      exact Int.toNat_of_nonneg (by omega)
    have big (j : Fin n) : x j + (k+1) ≤ z j := by
      have h : (z j : Int) = (y j : Int) - a j := eq j
      have lt : a j < 0 := down j
      have := hi j
      omega
    have step : Trace (intVec z) (v.map (mask sel)) (intVec y) := by
      have same : addEffect (intVec z) a = intVec y := by
        funext j
        rw [addEffect,eq]
        simp [intVec]
      rw [← same]
      apply Trace.of_prefixSafe
      intro l s e j
      obtain ⟨l',s',he,rfl,rfl⟩ := List.map_eq_append_iff.mp e
      rw [sum_mask]
      have ge := Nat.le_trans (large j) (Nat.le_trans (le j)
        (Nat.le_trans (Nat.le_add_right ..) (big j)))
      rw [he,wordMagnitude_append] at ge
      have := wordEffect_abs_le l' (sel j)
      unfold intVec
      omega
    exact ⟨z,v++u,big,walk.append loop,by rw [List.map_append]; exact step.append tr,
      by rw [List.length_append,Nat.succ_mul]; omega,by rw [wordMagnitude_append,Nat.succ_mul]; omega⟩

def backCost (B m : Nat) := m + (B+2*m)*m

theorem return_small (conn : ∃ v, EffectWalk E p r v ∧ v.length ≤ m ∧
    wordMagnitude v ≤ m ∧ wordMagnitude (v.map (mask sel)) ≤ m)
    (neg : SmallNegative sel E b r m) (x : Vec n) (le : dominates x b) (B : Nat) :
    ∃ y u, (∀ j, B ≤ y j) ∧ EffectWalk E p r u ∧
      Trace (intVec y) (u.map (mask sel)) (intVec x) ∧
      u.length ≤ backCost B m ∧ wordMagnitude u ≤ backCost B m := by
  obtain ⟨v,path,len,mag,lim⟩ := conn
  let s := v.map (mask sel)
  let L := wordMagnitude s
  have lm : L ≤ m := lim
  obtain ⟨y,u,hi,loop,tr,l,g⟩ := repeat_small neg x le (B+2*m)
  let z : Vec n := fun j => ((y j : Int) - wordEffect s j).toNat
  have big (j : Fin n) : B + L ≤ z j ∧ intVec z j = (y j : Int) - wordEffect s j := by
    have mag : (wordEffect s j).natAbs ≤ L := wordEffect_abs_le ..
    have := hi j
    simp only [z,intVec]
    omega
  have step : Trace (intVec z) s (intVec y) := by
    have same : addEffect (intVec z) (wordEffect s) = intVec y := by
      funext j
      rw [addEffect,(big j).2]
      simp [intVec]
    rw [← same]
    exact trace_from_wordMagnitude _ _ (fun j => Int.ofNat_le.mpr
      (Nat.le_trans (Nat.le_add_left ..) (big j).1))
  exact ⟨z,v++u,fun j => Nat.le_trans (Nat.le_add_right ..) (big j).1,
    path.append loop,by rw [List.map_append]; exact step.append tr,
    by rw [List.length_append]; exact Nat.add_le_add len l,
    by rw [wordMagnitude_append]; exact Nat.add_le_add mag g⟩

end AckermannBVASS.Tail


