import QECoeff
namespace AckermannBVASS.QE

theorem mapped (p : BooleanForm α) (f : α → β) :
    (p.map f).atoms = p.atoms.map f := by
  induction p <;> simp_all [BooleanForm.map,BooleanForm.atoms]

theorem test_bound {p : QuantifierFree (n+1)} {s : Sample n}
    (f : Bounded B C p) (g : Good B D s) (le : C ≤ D) (pos : 0 < B) :
    Bounded (next B) (larger B D) (test p s) := by
  have lb : B ≤ next B := Nat.le_trans (by simpa using Nat.mul_le_mul_left B pos)
    (Nat.le_add_right (B*B) _)
  have ld : D ≤ larger B D := Nat.le_trans (by simpa using Nat.mul_le_mul_right D pos)
    (Nat.le_add_right (B*D) _)
  unfold test
  split
  · simp [Bounded,BooleanForm.atoms]
  intro a m
  simp only [BooleanForm.atoms,List.singleton_append,List.mem_cons,mapped,List.mem_map] at m
  have r := Nat.le_trans pos lb
  rcases m with rfl|rfl|⟨t,m,rfl⟩
  · refine ⟨r,fun i => ?_,?_⟩
    · simpa [AffineTerm.scale] using Nat.le_trans (g.2.1 i) lb
    · simpa [AffineTerm.scale] using Nat.le_trans g.2.2 ld
  · refine ⟨?_,fun i => Nat.le_trans (g.2.1 i) lb,Nat.le_trans g.2.2 ld⟩
    have := Nat.le_trans g.1 lb
    simp only [modulus]
    cases e : s.den <;> simp_all
  exact sub_fits (f t m) g le pos

theorem any_bound (L : List (QuantifierFree n)) (h : ∀ t ∈ L, Bounded B C t) :
    Bounded B C (BooleanForm.any L) := by
  induction L with
  | nil => simp [Bounded,BooleanForm.any,BooleanForm.atoms]
  | cons t l ih =>
    intro a m
    rcases List.mem_append.mp (show a ∈ t.atoms ++ (BooleanForm.any l).atoms from m) with b|b
    · exact h t List.mem_cons_self a b
    exact ih (fun u g => h u (List.mem_cons_of_mem _ g)) a b

theorem eliminate_bound {p : QuantifierFree (n+1)} (f : Bounded B C p) (pos : 0 < B) :
    Bounded (next B) (larger B (C+B*step p)) (eliminate p) := by
  apply any_bound
  intro t m
  obtain ⟨s,g,rfl⟩ := List.mem_map.mp m
  exact test_bound f (choice_good f pos g) (Nat.le_add_right ..) pos

theorem prod_bound (L : List Nat) (h : ∀ x ∈ L, x ≤ B) : L.prod ≤ B^L.length := by
  induction L with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (ih (fun t g => h _ (List.mem_cons_of_mem _ g))) (h _ List.mem_cons_self)

theorem unique (l : List Nat) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp,unique _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le ..)

theorem step_bound {p : QuantifierFree n} (f : Bounded B C p) (pos : 0 < B) :
    step p ≤ B^(B+1) := by
  have h : ∀ x ∈ periods p, x ≤ B := by
    intro x m
    obtain ⟨a,g,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
    exact (f a g).1
  have nd : (periods p).Nodup := unique _
  have sub : periods p ⊆ List.range (B+1) := fun _ m => List.mem_range.mpr (Nat.lt_succ_of_le (h _ m))
  have le := nd.length_le_of_subset sub
  rw [List.length_range] at le
  exact Nat.le_trans (prod_bound _ h) (Nat.pow_le_pow_right pos le)
end AckermannBVASS.QE
