import NetworkCost
namespace AckermannBVASS.Inventory
open Rows Siblings Trees LinearBVASS Joint.Effective.Geometric

def childCount (s : Nat) := s*Small.chartLen s*Small.chartLen s
def childSize (s : Nat) := childCount s+s+childCount s*s

theorem child_elem : Elementary id childSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id Small.chartRad := by unfold Small.chartRad; elem_nat
  have b : Elementary id Small.chartLen := by unfold Small.chartLen; elem_nat
  unfold childSize childCount; elem_nat

theorem period_count (sel : Fin n → Fin d) {H : Fin m → Effect d} {a : Fin q → Effect d}
    (l : n ≤ s) (t : m ≤ s) (v : q ≤ s)
    (bound : ∀ i j, (H i j).natAbs ≤ s) (c : ∀ p j, (a p j).natAbs ≤ s) :
    (Siblings.periods (Cosets.charts sel H a)).length ≤ childCount s := by
  have each (p) := Small.chart_parts sel l t bound (c p)
  have len : (Cosets.charts sel H a).length ≤ s*Small.chartLen s := by
    apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (fun p => (each p).1))
    rw [List.length_finRange]; exact Nat.mul_le_mul_right _ v
  apply Nat.le_trans (List.length_filter_le ..)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply flat_on
  intro L m
  obtain ⟨p,_,g⟩ := List.mem_flatMap.mp m
  exact ((each p).2 L g).2.1

variable {T : Table D d q} {sel : Fin n → Fin d} {b : Vec n}

def FitsOutput (solve : Unary.Solver D d) (s : Nat) (out : Output sel T b) :=
  (out.lifts solve).length ≤ s ∧ (∀ z ∈ out.lifts solve, norm z.2 ≤ s) ∧
  ∀ p, Width s (out.failure p)

theorem saved_size {solve : Unary.Solver D d} {L : List (Child sel T b)}
    (length : L.length ≤ childCount s) (ok : ∀ c ∈ L, FitsOutput solve s c.data) :
    (saved solve L).entries.length ≤ childSize s ∧
    (∀ u ∈ (saved solve L).entries, norm u.2 ≤ childSize s) ∧
    ∀ p, Width (childSize s) (previous (past solve L) p) := by
  unfold childSize
  refine ⟨?_,?_,?_⟩
  · exact Nat.le_trans (flat_on _ L (fun c m => (ok c m).1))
      (Nat.le_trans (Nat.mul_le_mul_right _ length) (Nat.le_add_left ..))
  · intro z m
    obtain ⟨c,h,g⟩ := List.mem_flatMap.mp m
    exact Nat.le_trans ((ok c h).2.1 z g) (by omega)
  intro p
  apply Width.up (Width.union (past solve L) (fun t => t.fails p) (s := s) ?_)
  · rw [past,List.length_map]; omega
  intro t m
  obtain ⟨c,h,rfl⟩ := List.mem_map.mp m
  exact (ok c h).2.2 p
end AckermannBVASS.Inventory
