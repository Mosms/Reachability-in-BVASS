import TreeCost
namespace AckermannBVASS.Joint
open Siblings

theorem first_index (test : Nat → Bool) (h : ∃ k, test k = true)
    (ok : test k = true) : (seek test h).val ≤ k := by
  let f := fun j => if test j then some j else none
  have ex : ∃ j, (f j).isSome = true := ⟨k,by simp [f,ok]⟩
  suffices aux : ∀ i ≤ k, ∀ prior, (findSome f ex i prior).val ≤ k from aux 0 (Nat.zero_le _) (by simp)
  intro i le prior
  generalize eq : k - i = m
  induction m generalizing i with
  | zero =>
    have : i = k := by omega
    subst i
    rw [findSome]
    split
    · rename_i a e; simp [f,ok] at e; exact Nat.le_of_eq e.symm
    · rename_i e; simp [f,ok] at e
  | succ m ih =>
    rw [findSome]
    split
    · rename_i a e
      unfold f at e
      split at e
      · cases e; omega
      · contradiction
    · exact ih _ (by omega) _ (by omega)

theorem first_pair (f : Nat → Nat → Bool)
    (h : ∃ j, (List.range (j+1)).any (f j) = true)
    (le : k ≤ b) (ok : f b k = true) :
    let j := seek _ h
    (pick _ (f j.val) (List.any_eq_true.mp j.property)).val ≤ b := by
  let j := seek _ h
  have hj : j.val ≤ b := first_index _ h (List.any_eq_true.mpr
    ⟨k,List.mem_range.mpr (by omega),ok⟩)
  exact Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp
    (pick _ (f j.val) (List.any_eq_true.mp j.property)).property.1)) hj

theorem anchor_bound (L : LinearChart n) (A : List (Atom n))
    (good : ∀ a ∈ A, Ready a L) (le : k ≤ b)
    (run : ∀ a ∈ A, hit a (L.advance k).1 b = true) : (anchor L A good).val ≤ b := by
  let f := fun j k => A.all (fun a => hit a (L.advance k).1 j)
  have ok : f b k = true := List.all_eq_true.mpr run
  have h : ∃ j, (List.range (j+1)).any (f j) = true :=
    ⟨b,List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),ok⟩⟩
  exact first_pair f h le ok
end AckermannBVASS.Joint
