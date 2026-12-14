import RestrictedSize
namespace AckermannBVASS.Inventory
open Rows Restrict LinearBVASS Joint.Effective.Geometric Dimension

def LowerWidth (lower : Lower D d r) (s t : Nat) :=
  ∀ {q} (T : Table D d q) (bin : Rank.Binary (system T)) (rank : Bound T r),
    TableSize s T → ∀ p, Width t ((lower T bin rank).form p)

theorem boundary_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q r t} {T : Table D d q} (g : Strong T) (o : Fin q),
      TableSize s T → ∀ (rank : Bound T (r+1)) (bin : Rank.Binary (system T)),
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d) paths
      let N := network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (live : SideLeaves T) (lower : Lower D d r),
        let B := budget (max 2 D) k s
        LowerWidth lower B t →
        BoundaryWidth (boundary solve rank N tour bin gen live lower) s (B+t) := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,u⟩ := separator_cost
  obtain ⟨k,w⟩ := range_cost h
  obtain ⟨l,y⟩ := restriction_elem
  refine ⟨i+j+k+l,?_⟩
  intro s d q r t T g o a rank bin H side cof gen solve N tour live lower B run
    n sel cl no L _ le p
  let X := budget (max 2 D) i s
  let Y := budget (max 2 D) j X
  let Z := budget (max 2 D) k Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have sy := Nat.le_trans sx xy
  have sz := Nat.le_trans sy yz
  let a₀ := Eliminate.find sel H cl no
  obtain ⟨_,count,abs,_⟩ := f g o o a
  have mag (i) : (a₀.val i).natAbs ≤ Y := Nat.le_trans
    (u cl no (Nat.le_trans a.dim sx) count abs i)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  let R := rangeBound (routing solve N) solve a₀.val (Restrict.ceiling a₀.val L)
  have cap : R ≤ Z := w g o side cof gen (a.up sy) mag (Nat.le_trans le sy)
  have total : restrictionSize Z ≤ B := by
    unfold B budget; simp only [iterate_add]
    exact Nat.le_trans (y Z) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have table := (restriction_table (a.up sz) (fun i => Nat.le_trans (mag i) yz) cap).up total
  have red := (Dimension.drop N tour a₀.property rank (state q R) (value q R)).2
  have labels := run _ (Restrict.binary _ _ a₀.val T) red table
  change Width _ (Restrict.merge R (lower _ _ red).form p)
  unfold Restrict.merge
  apply Width.up (Width.union _ _ (fun i _ => labels i))
  apply Nat.add_le_add_right
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_finRange]
  exact table.states
end AckermannBVASS.Inventory
