import Planar.Paths.Funding

namespace Planar.Paths

/-- The prefix and suffix have the prescribed residues modulo the positive cycle effect.
The original suffix guard can be discarded: its absolute mass is funded at the target. -/
theorem one_star {x y : Int} (α β γ : Word)
    (prefixLegal : Legal x α) (cycleLegal : Legal 0 β) (positive : 0 < β.sum)
    (residue : β.sum ∣ y - x - α.sum - γ.sum)
    (gain : x + α.sum + γ.sum ≤ y) (suffixFund : (mass γ : Int) ≤ y) :
    ∃ k : Nat, Legal x (α ++ copies β k ++ γ) ∧
        x + (α ++ copies β k ++ γ).sum = y := by
  obtain ⟨c, hc⟩ := residue
  have cn : 0 ≤ c := by
    by_cases hn : 0 ≤ c
    · exact hn
    · have bad := Int.mul_neg_of_pos_of_neg positive (show c < 0 by omega)
      omega
  let k := c.toNat
  have hk : (k : Int) = c := Int.toNat_of_nonneg cn
  have sm : (copies β k).sum = β.sum * c := by rw [sum_copies, hk, Int.mul_comm]
  have finish : x + (α ++ copies β k).sum + γ.sum = y := by rw [List.sum_append, sm]; omega
  have prefixCycle := (legal_append _ _ _).2
    ⟨prefixLegal, legal_copies (legal_raise cycleLegal (legal_end prefixLegal))
        (Int.le_of_lt positive) k⟩
  have backward := legal_mass (back γ) (by rw [mass_back]; exact suffixFund)
  have suffixLegal := legal_back backward
  rw [back_back, sum_back] at suffixLegal
  refine ⟨k, (legal_append _ _ _).2 ⟨prefixCycle, ?_⟩, ?_⟩
  · rwa [show x + (α ++ copies β k).sum = y + -γ.sum by omega]
  · rw [List.sum_append]; omega

/-- Reverse a negative-gain path scheme and its concrete instantiation simultaneously. -/
theorem reverse_one_star {x y : Int} {a b c : Word} {k : Nat}
    (h : Legal y (a ++ copies b k ++ c)) (endpt : y + (a ++ copies b k ++ c).sum = x) :
    Legal x (back c ++ copies (back b) k ++ back a) ∧
      x + (back c ++ copies (back b) k ++ back a).sum = y := by
  have h' := legal_back h
  have hb : back (a ++ copies b k ++ c) = back c ++ copies (back b) k ++ back a := by
    simp [back_append, back_copies, List.append_assoc]
  rw [endpt, hb] at h'
  refine ⟨h', ?_⟩
  rw [← hb, sum_back]
  omega

end Planar.Paths
