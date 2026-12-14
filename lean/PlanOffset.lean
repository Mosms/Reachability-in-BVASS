import PeriodPlan
namespace AckermannBVASS.Inventory
open Small Joint.Effective.Geometric

variable {E : Fin q → Fin q → Effect d → Prop} {p : Fin q}
    {H : Fin m → Effect d} {w : Effect d} {base : List (Effect d)}

def adjust (H : Fin m → Effect d) (s : Nat) := factor H * (d*(s+s))
def coeffCost (H : Fin m → Effect d) (s A : Nat) := adjust H s + (adjust H s+1)*A + A

theorem fix_offset (h : ∀ i j, (H i j).natAbs ≤ s) (l : volume base ≤ s)
    (span : IntegerEffectSpan H (wordEffect base)) (i : Fin (m+m+1)) :
    ∃ z, weightedEffect H z = addEffect (offsetKind H i) (negEffect (wordEffect base)) ∧
      ∀ j, (z j).natAbs ≤ adjust H s := by
  have a : IntegerEffectSpan H (offsetKind H i) :=
    IntegerEffectSpan.of_signed ⟨[i],by funext j; simp [wordEffect]⟩
  obtain ⟨z,e,g⟩ := short_coeff (a.add span.neg)
  refine ⟨z,e,fun j => Nat.le_trans (g j) (Nat.mul_le_mul_left _ (edge_upper _ ?_))⟩
  intro r
  apply Nat.le_trans (Int.natAbs_add_le ..)
  rw [negEffect,Int.natAbs_neg]
  apply Nat.add_le_add _ (Nat.le_trans (wordEffect_abs_le ..)
    (Nat.le_trans (Nat.le_add_left ..) l))
  cases i using Fin.cases with
  | zero => exact Nat.zero_le _
  | succ i =>
    cases i using Fin.addCases with
    | left i => simpa only [offsetKind,Fin.cases_succ,Fin.addCases_left] using h i r
    | right i => simpa only [offsetKind,Fin.cases_succ,Fin.addCases_right,negEffect,Int.natAbs_neg] using h i r

theorem corrected (h : ∀ i j, (H i j).natAbs ≤ s) (l : volume base ≤ s)
    (span : IntegerEffectSpan H (wordEffect base)) (i : Fin (m+m+1))
    {v : Vec m} (pos : ∀ j, 0 < v j) (b : ∀ j, v j ≤ A)
    (dir : weightedEffect H (intVec v) = scaleEffect a w) :
    ∃ u : Vec m, (∀ j, u j ≤ coeffCost H s A) ∧ ∀ k : Nat,
      addEffect (wordEffect base) (weightedEffect H (fun j => (u j : Int)+k*(v j : Int))) =
        addEffect (scaleEffect ((adjust H s+1+k)*a) w) (offsetKind H i) := by
  obtain ⟨z,e,g⟩ := fix_offset h l span i
  let r := adjust H s+1
  let u : Vec m := fun j => (z j + (r : Int)*v j).toNat
  have eq : intVec u = fun j => z j + (r : Int)*intVec v j := by
    funext j
    have t := Nat.mul_le_mul_left r (show 1 ≤ v j from pos j)
    rw [Nat.mul_one] at t
    have := g j
    unfold u intVec
    rw [← Int.natCast_mul]
    exact Int.toNat_of_nonneg (by unfold r at *; omega)
  refine ⟨u,?_,?_⟩
  · intro j
    have t := Nat.mul_le_mul_left r (b j)
    have := g j
    unfold u coeffCost
    rw [← Int.natCast_mul]
    unfold r at *; omega
  intro k
  change addEffect _ (weightedEffect H (fun j => intVec u j+(k : Int)*intVec v j)) = _
  rw [eq,weightedEffect_add,weightedEffect_add,weightedEffect_scale,weightedEffect_scale,e,dir]
  funext j
  change _ = addEffect (scaleEffect ((r+k)*a) w) (offsetKind H i) j
  simp only [addEffect,negEffect,scaleEffect,Int.natCast_mul,Int.natCast_add,Int.add_mul,Int.mul_assoc]
  omega
end AckermannBVASS.Inventory
