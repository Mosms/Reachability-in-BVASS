import BasisCost
namespace AckermannBVASS.Inventory
open Rows Siblings LinearBVASS Joint Joint.Effective.Geometric

theorem projection_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → n ≤ s → Rank.Binary (system T) →
      let H := (data T paths g o).H
      ∀ (N : Residue.Network T H) (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin d) (M : List (Mark q n)),
        let solve := Family.solver (d := d) paths
        let b := project sel (Directions.demand solve N tour pos)
        (∀ p j, (N.base p j).natAbs ≤ s) → M.length ≤ s → (∀ z ∈ M, norm z.2 ≤ s) →
        Siblings.bound solve sel T b H N.base M ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,v⟩ := Pump.threshold_cost h
  obtain ⟨k,w⟩ := basis_cost h
  obtain ⟨r,c⟩ := Small.chart_elem
  refine ⟨i+j+k+r,?_⟩
  intro s d q n T g o a l bin H N tour pos sel M solve b base len sm
  let R := budget (max 2 D) (i+j) s
  let U := budget (max 2 D) (i+j+k) s
  have sr : s ≤ R := LinearBVASS.grow ..
  have su : s ≤ U := LinearBVASS.grow ..
  have br : norm b ≤ R := norm_upper _ (fun _ =>
    Nat.le_trans (v g o a bin N tour pos) (mono (Nat.le_refl _) (by omega) (Nat.le_refl _)))
  have box : boxBase solve sel T b M ≤ U := by
    unfold U budget; rw [iterate_add]
    exact w sel b M (a.up sr) (Nat.le_trans l sr) br (Nat.le_trans len sr)
      (fun z m => Nat.le_trans (sm z m) sr)
  obtain ⟨_,m,abs,_⟩ := f g o o a
  have up : budget (max 2 D) i s ≤ U := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (Small.chart_total sel (Nat.le_trans l su) (Nat.le_trans m up)
    (Nat.le_trans a.states su) (fun i j => Nat.le_trans (abs i j) up)
    (fun p j => Nat.le_trans (base p j) su) box)
    (Nat.le_trans (c U) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Inventory
