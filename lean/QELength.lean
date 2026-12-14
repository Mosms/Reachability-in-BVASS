import QEAtoms
namespace AckermannBVASS.QE

def length : BooleanForm α → Nat
  | .atom _ | .top | .bottom => 1
  | .not p => length p + 1
  | .and p q | .or p q => length p + length q + 1

theorem length_map (p : BooleanForm α) (f : α → β) : length (p.map f) = length p := by
  induction p <;> simp_all [BooleanForm.map,length]

theorem atoms_length (p : BooleanForm α) : p.atoms.length ≤ length p := by
  induction p <;> simp_all [BooleanForm.atoms,length] <;> omega

theorem test_length (p : QuantifierFree (n+1)) (s : Sample n) :
    length (test p s) ≤ length p + 4 := by
  unfold test; split <;> simp [length,length_map] <;> omega

theorem any_length (p : QuantifierFree (n+1)) (L : List (Sample n)) :
    length (BooleanForm.any (L.map (test p))) ≤ 1+L.length*(length p+5) := by
  induction L with
  | nil => simp [BooleanForm.any,length]
  | cons s L ih =>
    change length (test p s) + length (BooleanForm.any (L.map (test p))) + 1 ≤ _
    rw [List.length_cons,Nat.succ_mul]
    have := test_length p s
    omega

theorem roots_len (M : Nat) (a : LinearAtom (n+1)) :
    (roots M a).length = ((a.term.coefficients 0).natAbs * M+1)*2 := by
  unfold roots
  generalize e : List.range _ = l
  have h := congrArg List.length e
  rw [List.length_range] at h
  rw [h]
  clear e h
  induction l with
  | nil => rfl
  | cons i l ih => simp [ih,Nat.succ_mul,Nat.add_comm]; omega

theorem choices_len {p : QuantifierFree (n+1)} (h : Bounded B C p) :
    (choices p).length ≤ step p + length p * ((B*step p+1)*2) := by
  rw [choices,List.length_append,List.length_map,List.length_range]
  apply Nat.add_le_add_left
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (atoms_length p))
  have g (L : List (LinearAtom (n+1))) (f : ∀ a ∈ L, Fits B C a) :
      (L.flatMap (roots (step p))).length ≤ L.length * ((B*step p+1)*2) := by
    induction L with
    | nil => simp
    | cons a l ih =>
      rw [List.flatMap_cons,List.length_append,roots_len,List.length_cons,Nat.succ_mul l.length,Nat.add_comm]
      exact Nat.add_le_add (ih (fun _ m => f _ (List.mem_cons_of_mem _ m)))
        (Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.mul_le_mul_right _
          ((f a List.mem_cons_self).2.1 0))))
  exact g _ h

theorem length_bound {p : QuantifierFree (n+1)} (h : Bounded B C p) :
    length (eliminate p) ≤ 1+(step p + length p * ((B*step p+1)*2))*(length p+5) :=
  Nat.le_trans (any_length p (choices p)) (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (choices_len h)) _)
end AckermannBVASS.QE
