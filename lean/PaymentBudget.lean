import ReturnLimit
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory Executable
variable {T : Table D d q} {solve : Unary.Solver D d} {p r : Fin q} {w : List (Effect d)}

variable {H : Fin m → Effect d} {a b : Effect d}

theorem payment_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Rank.Binary (system T) →
      let H := (Inventory.data T paths g o).H
      ∀ {a b : Effect d} {m₀} (pos : 0 < m₀), m₀ ≤ s →
      edgeMagnitude a ≤ s → edgeMagnitude b ≤ s → Eliminate.Strict H a →
      ∀ (tail : TailEffect (Tail.edge T) p H a) (lat : InEffectLattice H b),
      let P := payment (Family.solver paths) a b m₀ pos tail lat
      let R := budget (max 2 D) k s
      P.k ≤ R ∧ P.n ≤ R ∧ wordMagnitude P.word ≤ R := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,g⟩ := supply_bank h
  obtain ⟨k,b⟩ := deposit_elem
  refine ⟨i+j+k,?_⟩
  intro s d q T st o p ht bin H a v m₀ pos ms mag vb strict tail lat
  let X := budget (max 2 D) (i+j) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have ix : budget (max 2 D) i s ≤ X := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have jx : budget (max 2 D) j s ≤ X := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  obtain ⟨_,m,abs,t⟩ := f st o p ht
  obtain ⟨bank,per,vol⟩ := g st o p ht bin a (fun i => Nat.le_trans (edge_abs_le _ _) mag) strict
  obtain ⟨u,y,z⟩ := bank_payment (ht.up sx) bank (Nat.le_trans t ix) (Nat.le_trans m ix)
    (fun i j => Nat.le_trans (abs i j) ix) (Nat.le_trans per jx) (fun i => Nat.le_trans (vol i) jx)
    (Nat.le_trans mag sx) (Nat.le_trans vb sx) pos (Nat.le_trans ms sx) tail strict lat (Family.solver paths)
  have lim : depositTotal X ≤ budget (max 2 D) (i+j+k) s :=
    Nat.le_trans (b X) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl _)))
  exact ⟨Nat.le_trans u lim,Nat.le_trans y lim,Nat.le_trans z lim⟩
end AckermannBVASS.Joint.Effective.Geometric
