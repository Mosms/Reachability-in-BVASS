import Planar.Paths.ScalarFamily

namespace Planar.Paths.ScalarFlat
open Height Control

theorem bounded_multiplicity {G : Graph Q} {x y : Int} (s : Scheme G p q) (W H : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int)≤a ∧ a≤W)
    (start : 0≤x) (finish : 0≤y) (smallX : x ≤ H) (smallY : y≤H)
    (joined : s.joins x y) :
    ∃ k : Nat, k ≤ 2*H + s.length*W ∧
      Legal x (s.pre.word ++ copies s.loop.word k ++ s.post.word) ∧
      x+(s.pre.word ++ copies s.loop.word k ++ s.post.word).sum = y := by
  obtain ⟨k,leg,target⟩ := joined
  have append := (legal_append _ _ _).mp leg
  have startPre := (legal_append _ _ _).mp append.1
  have a := sum_le s.pre.word
  have a' := legal_end (legal_mass s.pre.word (Int.le_refl _))
  have b := sum_le s.post.word
  have b' := legal_end (legal_mass s.post.word (Int.le_refl _))
  have aM := mass_bound s.pre.word W (s.pre.bounded W bd)
  have bM := mass_bound s.post.word W (s.post.bounded W bd)
  have cap : mass s.pre.word+mass s.post.word ≤ s.length * W := by
    unfold Scheme.length; rw [Nat.add_mul,Nat.add_mul]; omega
  have e := target
  simp only [List.sum_append,sum_copies] at e
  by_cases zero : s.loop.word.sum=0
  · refine ⟨0,by omega,?_,?_⟩
    · simp only [copies,List.append_nil]
      apply (legal_append _ _ _).mpr
      exact ⟨startPre.1,by simpa [List.sum_append,sum_copies,zero] using append.2⟩
    · simpa [copies,List.sum_append,zero] using e
  · refine ⟨k,?_,leg,target⟩
    by_cases pos : 0<s.loop.word.sum
    · have h := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤s.loop.word.sum-1 by omega)
      rw [Int.mul_sub,Int.mul_one] at h; omega
    · have h := Int.mul_nonneg (show 0≤(k:Int) by omega) (show 0≤ -1-s.loop.word.sum by omega)
      rw [Int.mul_sub,Int.mul_neg,Int.mul_one] at h; omega

end Planar.Paths.ScalarFlat
