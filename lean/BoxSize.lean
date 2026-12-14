import BoxSolve
namespace AckermannBVASS.Small

theorem row_power (E : EquationSystem n) (lim : ∀ a ∈ E, 2 * weight a + 1 ≤ W) :
    radius E ≤ W ^ (2 ^ E.length - 1) := by
  induction E with
  | nil => simp [radius]
  | cons a E ih =>
    have w := lim _ List.mem_cons_self
    have h := ih (fun _ m => lim _ (List.mem_cons_of_mem _ m))
    have p := radius_pos E
    have z := Nat.pow_pos (n := E.length) (by decide : 0 < 2)
    let m := 2 ^ E.length - 1
    have e : 2 ^ (a :: E).length - 1 = 1+m+m := by
      rw [List.length_cons,Nat.pow_succ]; unfold m; omega
    have scale : 2*(weight a*radius E)+1 ≤ W*radius E := by
      apply Nat.le_trans _ (Nat.mul_le_mul_right (radius E) w)
      rw [Nat.succ_mul (2*weight a),Nat.mul_assoc]
      omega
    rw [radius,e,Nat.pow_add,Nat.pow_add,Nat.pow_one]
    exact Nat.mul_le_mul (Nat.le_trans scale (Nat.mul_le_mul_left _ h)) h

theorem box_length (K n : Nat) : (boxVectors K n).length = (K+1)^n := by
  induction n with
  | zero => simp [boxVectors]
  | succ n ih =>
    have aux (l : List Nat) :
        (l.flatMap fun v => (boxVectors K n).map (fun x => (Fin.cases v x : Vec (n+1)))).length =
          l.length * (K+1)^n := by
      induction l with
      | nil => simp
      | cons u l h => simp [h,ih,Nat.add_comm,Nat.add_mul]
    rw [boxVectors,aux,List.length_range,Nat.pow_succ,Nat.mul_comm]

private def pair : EquationSystem 2 := [⟨fun j => if j = 0 then 1 else -1,0⟩]
private def shift : EquationSystem 1 := [⟨fun _ => 1,-3⟩]
private def inconsistent : EquationSystem 1 := [⟨fun _ => 2,-3⟩]
#guard (present pair).length == 1
#guard ((present pair).map fun c => c.2.length) == [1]
#guard ((present shift).map fun c => c.1 0) == [3]
#guard (present inconsistent).isEmpty

end AckermannBVASS.Small
