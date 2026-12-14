import AckermannBVASS.IntegerSolutionMonoids
namespace AckermannBVASS.Small
variable {a : AffineTerm n} {b x : Vec n} {ps : List (Vec n)} {M : Nat}

theorem pickRow (ne : ps ≠ []) (eq : a.value (add b (sumList ps)) = 0)
    (small : (a.value b).natAbs ≤ M)
    (bounded : ∀ p ∈ ps, (a.homogeneous.value p).natAbs ≤ M) :
    ∃ p ∈ ps, (a.value (add b p)).natAbs ≤ M := by
  apply Classical.byContradiction
  intro bad
  have fail (p) (m : p ∈ ps) : M < (a.value b + a.homogeneous.value p).natAbs := by
    rw [← AffineTerm.value_add_args]
    exact Nat.lt_of_not_ge (fun h => bad ⟨p,m,h⟩)
  have sign (xs : List (Vec n)) (sub : xs ⊆ ps) (nz : xs ≠ []) :
      (0 ≤ a.value b → 0 < a.homogeneous.value (sumList xs)) ∧
      (a.value b < 0 → a.homogeneous.value (sumList xs) < 0) := by
    induction xs with
    | nil => contradiction
    | cons p xs ih =>
      have h := fail p (sub List.mem_cons_self)
      have g := bounded p (sub List.mem_cons_self)
      by_cases e : xs = []
      · subst xs
        have same : sumList [p] = p := by funext j; simp [sumList]
        rw [same]
        omega
      have t := ih (fun _ m => sub (List.mem_cons_of_mem _ m)) e
      rw [sumList_cons,AffineTerm.homogeneous_add]
      omega
  have := sign ps (fun _ h => h) ne
  rw [AffineTerm.value_add_args] at eq
  omega

theorem splitRow (h : p ∈ ps) :
    ∃ qs, qs ⊆ ps ∧ qs.length+1 = ps.length ∧ sumList ps = add p (sumList qs) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem h
  refine ⟨l++r,fun _ m => ?_,by simp [Nat.add_assoc],?_⟩
  · simp only [List.mem_append,List.mem_cons] at *
    exact m.imp_right Or.inr
  rw [sumList_append,sumList_cons,sumList_append]
  funext j
  simp only [add]; omega

theorem interval {L : List Int} (h : L.Nodup) (lim : ∀ z ∈ L, z.natAbs ≤ M) :
    L.length ≤ 2*M+1 := by
  let S := (List.range (2*M+1)).map (fun k : Nat => (k : Int) - M)
  have sub : L ⊆ S := by
    intro z m
    have := lim z m
    exact List.mem_map.mpr ⟨(z+M).toNat,List.mem_range.mpr (by omega),by omega⟩
  simpa [S] using h.length_le_of_subset sub

end AckermannBVASS.Small
