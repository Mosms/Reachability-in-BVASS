import LinearBVASS
namespace LinearBVASS
open AckermannBVASS

def charge (a : Nat) : List Nat → Nat → Nat
  | [], x => budget 2 a x
  | k::l, x => budget (2+l.length) (k*a) (charge a l x)

theorem reserve (a x : Nat) (l : List Nat) : budget 2 a x ≤ charge a l x := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih => exact Nat.le_trans ih (grow _ _ _)

theorem charge_bound (a : Nat) (l : List Nat) (h : ∀ k ∈ l, k ≤ x) :
    charge a l x ≤ budget (2+l.length) a x := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons k l ih =>
    let i := 2+l.length
    have lim := h k List.mem_cons_self
    have u := ih fun j m => h j (List.mem_cons_of_mem _ m)
    change budget i (k*a) (charge a l x) ≤ budget (i+1) a x
    refine Nat.le_trans (mono (Nat.le_refl i) (Nat.mul_le_mul_right a lim) u) ?_
    have e : budget i (x*a) (budget i a x) = budget i ((x+1)*a) x := by
      unfold budget
      rw [Nat.succ_mul,Nat.add_comm (x*a),iterate_add]
    rw [e]
    exact collapse ..

theorem spend (c : List.Lex Nat.lt r l) (len : r.length = l.length)
    (step : y ≤ budget 2 a x) (bound : ∀ k ∈ r, k ≤ y) :
    charge a r y ≤ charge a l x := by
  induction c with
  | nil => simp at len
  | @cons k r l _ ih =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    rw [charge,charge,len]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (ih len (fun j h => bound j (List.mem_cons_of_mem _ h)))
  | @rel k r j l lt =>
    simp only [List.length_cons,Nat.succ.injEq] at len
    have small := charge_bound a r (fun t h => bound t (List.mem_cons_of_mem _ h))
    have start := Nat.le_trans step (reserve a x l)
    rw [charge,charge,len]
    rw [len] at small
    let i := 2+l.length
    have e : budget i (k*a) (budget i a (charge a l x)) = budget i ((k+1)*a) (charge a l x) := by
      unfold budget
      rw [Nat.succ_mul,Nat.add_comm (k*a),iterate_add]
    refine Nat.le_trans (mono (Nat.le_refl i) (Nat.le_refl (k*a))
      (Nat.le_trans small (mono (Nat.le_refl _) (Nat.le_refl _) start))) ?_
    rw [e]
    exact mono (Nat.le_refl _) (Nat.mul_le_mul_right a lt) (Nat.le_refl _)

end LinearBVASS
