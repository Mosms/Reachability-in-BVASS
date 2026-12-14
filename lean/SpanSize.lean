import SmallBank
namespace AckermannBVASS.Small
open Joint.PlaneRank Eliminate

theorem rename_bound (a : Effect m) (f : Fin m → Fin n) (l : ∀ i, (a i).natAbs ≤ W)
    (j : Fin n) : (renameRow m a f j).natAbs ≤ m*W := by
  induction m with
  | zero => simp [renameRow]
  | succ m ih =>
    rw [renameRow,Nat.succ_mul,Nat.add_comm (m*W)]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    refine Nat.add_le_add ?_ (ih _ _ (fun i => l i.succ))
    change (if j = f 0 then a 0 else 0).natAbs ≤ W
    split
    · exact l 0
    exact Nat.zero_le _

variable {H : Fin m → Effect d}
theorem row_mag (bound : ∀ i j, (H i j).natAbs ≤ W) (j : Fin d) :
    weight (Cosets.row id H (fun _ => 0) j) ≤ (d+(m+m))*(m*W+m*W+1) := by
  have h (f : Fin m → Fin (d+(m+m))) (i) :=
    rename_bound (fun l => H l j) f (fun l => bound l j) i
  unfold weight
  rw [show (Cosets.row id H (fun _ => 0) j).constant = 0 by
    simp [Cosets.row,AffineTerm.add,AffineTerm.scale,Invariant.coord],Int.natAbs_zero,Nat.zero_add]
  apply edge_upper
  intro i
  simp only [Cosets.row,AffineTerm.add,AffineTerm.scale,id_eq,Invariant.coord,Int.neg_one_mul]
  apply Nat.le_trans (Int.natAbs_add_le ..)
  apply Nat.add_le_add
  · apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_neg]
    exact Nat.add_le_add (h ..) (h ..)
  · rw [Int.natAbs_neg]
    unfold coordinateRow
    split <;> decide

theorem factor_bound (bound : ∀ i j, (H i j).natAbs ≤ W) :
    factor H ≤ 2^d * (2*((d+(m+m))*(m*W+m*W+1))+1)^(2^d-1) := by
  rw [← box_length 1 d]
  apply sum_map
  intro z _
  let a := oriented H (fun j => z j == 1)
  have h (i j) : (a i j).natAbs ≤ W := by
    unfold a oriented; split <;> simpa using bound i j
  have p := row_power (spanSystem a) (W := 2*((d+(m+m))*(m*W+m*W+1))+1) (by
    intro r mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (row_mag h j)))
  simpa only [spanSystem,Cosets.equations,List.length_map,List.length_finRange,box_length] using p

theorem weight_bound (bound : ∀ i j, (H i j).natAbs ≤ W) (j : Fin d) :
    weight (row H j) ≤ m*W+m*W := by
  have g : (weightedEffect H (fun _ => 1) j).natAbs ≤ m*W := by
    have e : weightedEffect H (fun _ => 1) j =
        wordEffect ((List.finRange m).map H) j := by
      simp [weightedEffect,wordEffect,List.finRange,Function.comp_def]
    rw [e]
    generalize eq : List.finRange m = L
    suffices h : (wordEffect (L.map H) j).natAbs ≤ L.length*W by simpa [← eq] using h
    clear eq
    induction L with
    | nil => simp [wordEffect]
    | cons i L ih =>
      rw [List.map_cons,wordEffect_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (bound i j) ih)
  exact Nat.add_le_add g (edge_upper _ (fun i => bound i j))

theorem weights_bound {w : Effect d} (bound : ∀ i j, (H i j).natAbs ≤ W) (le : ∀ j, (w j : Int).natAbs ≤ U) :
    weightLimit H w ≤ (2*((m+1)*(W+U)+(m+1)*(W+U))+1)^(2^d-1)+1 := by
  have h (i j) : (aug H w i j).natAbs ≤ W+U := by
    cases i using Fin.cases with
    | zero => simpa [aug,negEffect] using Nat.le_trans (le j) (Nat.le_add_left U W)
    | succ i => simpa [aug] using Nat.le_trans (bound i j) (Nat.le_add_right W U)
  have p := row_power (rows (aug H w)) (W := 2*((m+1)*(W+U)+(m+1)*(W+U))+1) (by
    intro r mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (weight_bound h j)))
  apply Nat.succ_le_succ
  simpa only [rows,List.length_map,List.length_finRange] using p
end AckermannBVASS.Small
