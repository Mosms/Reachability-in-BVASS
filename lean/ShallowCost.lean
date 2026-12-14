import SearchCost
namespace AckermannBVASS.Joint
open LinearBVASS

theorem shallow_count (b : Vec d) (P : List (Vec d)) (N : Nat) :
    (LinearChart.shallow N b P).length = P.length*N := by
  induction P with
  | nil => simp [LinearChart.shallow]
  | cons p P ih => simp [LinearChart.shallow,ih,Nat.add_mul,Nat.add_comm]

theorem shallow_step {b : Vec d} {P : List (Vec d)} {U : LinearChart d}
    (m : U ∈ LinearChart.shallow N b P) :
    U.2 ⊆ P ∧ ∃ p ∈ P, ∃ j < N, U.1 = add b (nsmul j p) := by
  induction P generalizing U with
  | nil => simp [LinearChart.shallow] at m
  | cons p P ih =>
    rw [LinearChart.shallow] at m
    rcases List.mem_append.mp m with t | t
    · obtain ⟨j,h,rfl⟩ := List.mem_map.mp t
      exact ⟨fun _ g => List.mem_cons_of_mem _ g,p,List.mem_cons_self,j,List.mem_range.mp h,rfl⟩
    obtain ⟨⟨v,Q⟩,h,rfl⟩ := List.mem_map.mp t
    obtain ⟨inc,w,mem,rest⟩ := ih h
    exact ⟨List.cons_subset_cons _ inc,w,List.mem_cons_of_mem _ mem,rest⟩

theorem norm_upper (z : Vec d) (h : ∀ j, z j ≤ u) : norm z ≤ u := by
  rw [norm,RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _)]
  apply RecordTree.maximum_le
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact h j

theorem shallow_growth {L U : LinearChart d} (m : U ∈ LinearChart.shallow (N+2) L.1 L.2)
    (linear : N ≤ a*(norm L.1+1)) (lim : ∀ p ∈ L.2, norm p ≤ B) :
    norm U.1+1 ≤ (1+(a+2)*B)*(norm L.1+1) := by
  obtain ⟨_,p,h,j,lt,e⟩ := shallow_step m
  have le : j ≤ (a+2)*(norm L.1+1) := by rw [Nat.add_mul]; omega
  have point (i : Fin d) : U.1 i ≤ norm L.1 + (a+2)*(norm L.1+1)*B := by
    rw [e]
    exact Nat.add_le_add (norm_covers _ _) (Nat.mul_le_mul le (Nat.le_trans (norm_covers p i) (lim p h)))
  have := norm_upper _ point
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (a+2) B]
  omega

inductive Deletions (a : Nat) : LinearChart d → LinearChart d → Nat → Prop where
  | stop : Deletions a L L 0
  | more {L U V : LinearChart d} (N : Nat) : N ≤ a*(norm L.1+1) →
      U ∈ LinearChart.shallow (N+2) L.1 L.2 →
      Deletions a U V k → Deletions a L V (k+1)

theorem Deletions.bound {L V : LinearChart d} (t : Deletions a L V k)
    (lim : ∀ p ∈ L.2, norm p ≤ B) :
    k + V.2.length ≤ L.2.length ∧ norm V.1+1 ≤ (1+(a+2)*B)^k*(norm L.1+1) := by
  induction t with
  | stop => simp
  | @more L U V k N h m _ ih =>
    obtain ⟨len,le⟩ := ih (fun p hp => lim p ((shallow_step m).1 hp))
    have short := (LinearChart.shallow_correct _ _ _ m).1
    refine ⟨by omega,?_⟩
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans le (Nat.mul_le_mul_left _ (shallow_growth m h lim))

end AckermannBVASS.Joint
