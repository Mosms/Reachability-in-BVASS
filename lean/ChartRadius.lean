import InteriorCost
namespace AckermannBVASS.Small
open Joint Joint.PlaneRank Eliminate LinearBVASS

def chartRad (s : Nat) := (2*(s+(s+(s+s))*(s*s+s*s+1))+1)^(2^s)
def chartLen (s : Nat) := (chartRad s+1)^(s+(s+s))
def chartTotal (s : Nat) := s*chartLen s*(chartRad s+s*(chartLen s*chartRad s))

theorem chart_elem : Elementary id chartTotal := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id chartRad := by unfold chartRad; elem_nat
  have b : Elementary id chartLen := by unfold chartLen; elem_nat
  unfold chartTotal; elem_nat

variable {H : Fin m → Effect d} (sel : Fin n → Fin d)

theorem shifted_row {a : Effect d} (bound : ∀ i j, (H i j).natAbs ≤ s)
    (c : ∀ j, (a j).natAbs ≤ s) (j : Fin n) :
    weight (Cosets.row sel H a j) ≤ s+(n+(m+m))*(m*s+m*s+1) := by
  have h (f : Fin m → Fin (n+(m+m))) (i) :=
    rename_bound (fun l => H l (sel j)) f (fun l => bound l (sel j)) i
  unfold weight
  apply Nat.add_le_add
  · simpa [Cosets.row,AffineTerm.add,AffineTerm.scale,Invariant.coord] using c (sel j)
  apply edge_upper
  intro i
  simp only [Cosets.row,AffineTerm.add,AffineTerm.scale,Invariant.coord,Int.neg_one_mul]
  apply Nat.le_trans (Int.natAbs_add_le ..)
  apply Nat.add_le_add
  · apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_neg]
    exact Nat.add_le_add (h ..) (h ..)
  · rw [Int.natAbs_neg]
    unfold coordinateRow
    split <;> decide

theorem chart_range {a : Effect d} (l : n ≤ s) (t : m ≤ s)
    (bound : ∀ i j, (H i j).natAbs ≤ s) (c : ∀ j, (a j).natAbs ≤ s) :
    radius (Cosets.equations sel H a) ≤ chartRad s := by
  apply Nat.le_trans (row_power _ (W := 2*(s+(n+(m+m))*(m*s+m*s+1))+1) ?_)
  · simp only [Cosets.equations,List.length_map,List.length_finRange]
    apply Inventory.power_expand _ l (Nat.succ_pos _)
    width_mono
  intro r mem
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (shifted_row sel bound c j))

theorem chart_boxes (P : Vec r → Bool) (h : K ≤ chartRad s) (l : r ≤ s+(s+s)) :
    (minimalBox P K).length ≤ chartLen s := by
  unfold minimalBox
  apply Nat.le_trans (List.length_filter_le ..)
  apply Nat.le_trans (List.length_filter_le ..)
  rw [box_length]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ h) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) l)

theorem chart_parts {a : Effect d} (l : n ≤ s) (t : m ≤ s)
    (bound : ∀ i j, (H i j).natAbs ≤ s) (c : ∀ j, (a j).natAbs ≤ s) :
    (Cosets.presentation sel H a).length ≤ chartLen s ∧
    ∀ L ∈ Cosets.presentation sel H a, norm L.1 ≤ chartRad s ∧
      L.2.length ≤ chartLen s ∧ ∀ v ∈ L.2, norm v ≤ chartRad s := by
  have b := chart_range sel l t bound c
  have u : n+(m+m) ≤ s+(s+s) := by omega
  constructor
  · unfold Cosets.presentation present
    rw [List.length_map,List.length_map]
    exact chart_boxes _ b u
  intro L mem
  obtain ⟨A,g,rfl⟩ := List.mem_map.mp mem
  obtain ⟨v,z,rfl⟩ := List.mem_map.mp g
  refine ⟨norm_upper _ (fun _ => Nat.le_trans (QE.entry z _) b),?_,?_⟩
  · rw [List.length_map]
    exact chart_boxes _ b u
  intro p h
  obtain ⟨w,f,rfl⟩ := List.mem_map.mp h
  exact norm_upper _ (fun _ => Nat.le_trans (QE.entry f _) b)

theorem chart_total {a : Fin q → Effect d} (l : n ≤ s) (t : m ≤ s) (v : q ≤ s)
    (bound : ∀ i j, (H i j).natAbs ≤ s) (c : ∀ p j, (a p j).natAbs ≤ s) (r : B ≤ s) :
    Siblings.radius B (Cosets.charts sel H a) ≤ chartTotal s := by
  have each (p) := chart_parts sel l t bound (c p)
  have len : (Cosets.charts sel H a).length ≤ s*chartLen s := by
    apply Nat.le_trans (flat_bound _ _ (fun p => (each p).1))
    rw [List.length_finRange]
    exact Nat.mul_le_mul_right _ v
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply sum_map
  intro L mem
  obtain ⟨p,_,g⟩ := List.mem_flatMap.mp mem
  obtain ⟨base,periods,small⟩ := (each p).2 L g
  exact Nat.add_le_add base (Nat.mul_le_mul r (Nat.le_trans (sum_map _ _ small)
    (Nat.mul_le_mul_right _ periods)))
end AckermannBVASS.Small
