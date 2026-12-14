import LexCost
namespace LinearBVASS

def counts (L : List Nat) : Nat → List Nat
  | 0 => []
  | m+1 => L.count (m+3) :: counts L m

theorem size (L : List Nat) (m : Nat) : (counts L m).length = m := by
  induction m <;> simp_all [counts]

theorem fits (m : Nat) (h : L.length ≤ x) : ∀ j ∈ counts L m, j ≤ x := by
  induction m with
  | zero => simp [counts]
  | succ m ih =>
    rw [counts]
    intro j mem
    rcases List.mem_cons.mp mem with rfl | t
    · exact Nat.le_trans List.count_le_length h
    exact ih j t

theorem replacement (U W : List Nat) (lo : 3 ≤ r) (hi : r ≤ m+2) (lt : ∀ j ∈ V, j < r) :
    List.Lex Nat.lt (counts (U ++ V ++ W) m) (counts (U ++ r :: W) m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have absent : (m+3) ∉ V := fun h => by have := lt _ h; omega
    rw [counts,counts]
    simp only [List.count_append,List.count_eq_zero_of_not_mem absent,List.count_cons,
      Nat.add_zero,beq_iff_eq]
    by_cases e : r = m+3
    · rw [ite_eq_left e]; exact .rel (Nat.lt_succ_self _)
    · rw [ite_eq_right e,Nat.add_zero]; exact .cons (ih (by omega))

/-- Each step includes normalization and the shallow cases preceding the next
    strict rank reduction. The resource includes the number of remaining tests. -/
inductive Branch (a m : Nat) : List Nat → Nat → Nat → Prop where
  | finish : y ≤ budget 2 a x → Branch a m L x y
  | replace (U V W : List Nat) (r : Nat) : 3 ≤ r → r ≤ m+2 → (∀ j ∈ V, j < r) →
      y ≤ budget 2 a x → (U ++ V ++ W).length ≤ y →
      Branch a m (U ++ V ++ W) y z → Branch a m (U ++ r :: W) x z

theorem Branch.potential (b : Branch a m L x y) : y ≤ charge a (counts L m) x := by
  induction b with
  | finish h => exact Nat.le_trans h (reserve ..)
  | replace U V W r lo hi lt step len _ ih =>
    exact Nat.le_trans ih (spend (replacement U W lo hi lt) (by rw [size,size]) step (fits _ len))

theorem Branch.cost (b : Branch a (R-2) L x y) (h : L.length ≤ x) :
    y ≤ budget (max 2 R) a x := by
  have g := Nat.le_trans b.potential (charge_bound a _ (fits _ h))
  rwa [size,show 2+(R-2) = max 2 R by omega] at g
end LinearBVASS
