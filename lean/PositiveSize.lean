import DirectionSize
namespace AckermannBVASS.Inventory
open LinearBVASS Directions Small

def signedList (H : Fin m → Effect d) : Fin (m+m) → Effect d :=
  Fin.addCases H (fun j => negEffect (H j))

theorem signed_weight (H : Fin m → Effect d) (u : Vec (m+m)) :
    weightedEffect (signedList H) (intVec u) =
    weightedEffect H (fun i => (u (i.castAdd m) : Int) - u (i.natAdd m)) := by
  have ne : weightedEffect (fun j => negEffect (H j)) (fun i => intVec u (i.natAdd m)) =
      weightedEffect H (fun i => -(u (i.natAdd m) : Int)) := by
    funext j; simp [weightedEffect,intVec,negEffect,Int.mul_neg,Int.neg_mul]
  unfold signedList
  rw [weightedEffect_blocks,ne,← weightedEffect_add]
  simp [intVec,Int.sub_eq_add_neg]

theorem positive_small : ∃ k, ∀ {s d m} {H : Fin m → Effect d},
    d ≤ s → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) → Pump.Positive H →
    ∃ a, IntegerEffectSpan H a ∧ (∀ j, 0 < a j) ∧ ∀ j, (a j).natAbs ≤ budget 2 k s := by
  obtain ⟨i,f⟩ := chosen_size
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,b⟩ := x.plus x
  refine ⟨j+i,?_⟩
  intro s d m H l t h pos
  let sel : Fin 0 → Fin d := Fin.elim0
  have off (j : Fin d) : seen sel j = false :=
    Bool.eq_false_iff.mpr (fun e => by obtain ⟨i,_⟩ := (seen_spec ..).mp e; exact Fin.elim0 i)
  have valid : ∃ v, Valid sel (signedList H) v := by
    obtain ⟨a,⟨w,rfl⟩,hi⟩ := pos
    let v : Vec (m+m) := Fin.addCases (fun i => (w i).toNat+1) (fun i => (-w i).toNat+1)
    refine ⟨v,?_,?_⟩
    · intro i
      cases i using Fin.addCases with
      | left => simp only [v,Fin.addCases_left]; omega
      | right => simp only [v,Fin.addCases_right]; omega
    have eq : weightedEffect (signedList H) (intVec v) = weightedEffect H w := by
      rw [signed_weight]
      congr 1
      funext i
      simp only [v,Fin.addCases_left,Fin.addCases_right]; omega
    intro j
    simpa [off,eq] using hi j
  cases e : Directions.choose sel (signedList H) with
  | none => exact (missing _ _ e valid).elim
  | some u =>
    have v := chosen _ _ e
    refine ⟨_,⟨_,(signed_weight H u).symm⟩,fun j => ?_,fun j => ?_⟩
    · simpa [off] using v.2 j
    have a (i r) : (signedList H i r).natAbs ≤ s+s := by
      cases i using Fin.addCases with
      | left i => simpa only [signedList,Fin.addCases_left] using Nat.le_trans (h i r) (Nat.le_add_right s s)
      | right i => simpa only [signedList,Fin.addCases_right,negEffect,Int.natAbs_neg] using
          Nat.le_trans (h i r) (Nat.le_add_right s s)
    have z := (f (by omega) (by omega) a e).2
    rw [Directions.cast v,intVec,Int.natAbs_natCast]
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (Nat.le_trans (norm_covers _ j) z)
      (mono (Nat.le_refl _) (Nat.le_refl _) (b s))
end AckermannBVASS.Inventory
