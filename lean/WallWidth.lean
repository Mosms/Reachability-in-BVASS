import CatalogueWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q}


def WallSize (s : Nat) {H : Fin m → Effect d} (a : Face H) :=
  a.level ≤ s ∧ ∀ j, (a.row j).natAbs ≤ s

theorem wall_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m r t} {T : Table D d q} {H : Fin m → Effect d}
      (g : Dimension.Strong T) (o : Fin q) (side : Residue.side T o)
      (cof : Cofinal (system T) o) (gen : Dimension.Generated T H), TableSize s T →
      let solve := Family.solver (d := d) paths
      let N := Dimension.network solve g o side cof gen
      ∀ (bin : Binary (system T)) (live : SideLeaves T) (rank : Dimension.Bound T (r+1))
        (tour : Directions.Tour N) (low : Lower D d r),
      let C : Dimension.Core T r H := ⟨bin,live,rank,N,tour,gen⟩
      let B := budget (max 2 D) k s
      LowerWidth low B t → ∀ a, WallSize s a → ∀ p,
        Width (B+t) ((Zone.extend solve C low a).val p) := by
  obtain ⟨i,f⟩ := range_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,u⟩ := x.plus x
  obtain ⟨k,v⟩ := restriction_elem
  refine ⟨i+j+k,?_⟩
  intro s d q m r t T H g o side cof gen ht solve N bin live rank tour low C B run a ha p
  let R := rangeBound (routing solve N) solve a.row a.level
  let X := budget (max 2 D) i s
  let Y := budget (max 2 D) (i+j) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have sy : s ≤ Y := LinearBVASS.grow ..
  have cap : R ≤ Y := by
    have b : rangeBound (routing solve N) solve a.row (Restrict.ceiling a.row a.level) ≤ X :=
      f g o side cof gen ht ha.2 ha.1
    apply Nat.le_trans _ (subsequent j (Nat.le_refl X))
    apply Nat.le_trans _ (Nat.le_trans (u X) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
    change R ≤ X+X
    have := ha.1
    unfold R rangeBound at *
    omega
  have size : restrictionSize Y ≤ B := Nat.le_trans (v Y)
    (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent k (Nat.le_refl Y)))
  have table := (restriction_table (ht.up sy) (fun j => Nat.le_trans (ha.2 j) sy) cap).up size
  have red := (Dimension.drop N tour a.sep rank (state q R) (value q R)).2
  have labels := run _ (Restrict.binary _ _ a.row T) red table
  change Width _ (Restrict.merge R (low _ _ red).form p)
  unfold Restrict.merge
  apply Width.up (Width.union _ _ (fun i _ => labels i))
  apply Nat.add_le_add_right
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_finRange]
  exact table.states
end AckermannBVASS.Joint.Effective.Geometric
