import WordSearch
namespace AckermannBVASS.Joint
open Siblings

theorem find_first (f : Nat → Option α) (h : ∃ k, (f k).isSome = true)
    (i : Nat) (prior : ∀ j, j < i → f j = none) (hit : f n = some v) :
    ∃ k ≤ n, f k = some (findSome f h i prior).val := by
  have le : i ≤ n := Nat.le_of_not_lt (fun g => by have := prior n g; rw [hit] at this; contradiction)
  rw [findSome]
  split
  · rename_i a e; exact ⟨i,le,e⟩
  exact find_first f h (i+1) _ hit
termination_by n-i
decreasing_by
  have ne : i ≠ n := by intro eq; subst i; simp_all
  omega

theorem seek_le (test : Nat → Bool) (h : ∃ k, test k = true) (m : test n = true) :
    (seek test h).val ≤ n := by
  let f := fun i => if test i then some i else none
  have e : f n = some n := by simp [f,m]
  have g : ∃ k, (f k).isSome = true := ⟨n,by simp [e]⟩
  obtain ⟨k,l,u⟩ := find_first f g 0 (by simp) e
  change (if test k then some k else none) = some _ at u
  split at u
  · exact Nat.le_trans (Nat.le_of_eq (Option.some.inj u).symm) l
  contradiction
end AckermannBVASS.Joint

