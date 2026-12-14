import BoxProjection
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

theorem wall_safe {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m r M} {T : Table D d q} {H : Fin m → Effect d}
      (g : Dimension.Strong T) (o : Fin q) (side : Residue.side T o)
      (cof : Cofinal (system T) o) (gen : Dimension.Generated T H), TableSize s T →
      let solve := Family.solver (d := d) paths
      let N := Dimension.network solve g o side cof gen
      ∀ (bin : Binary (system T)) (live : SideLeaves T) (rank : Dimension.Bound T (r+1))
        (tour : Directions.Tour N) (low : Lower D d r),
      let C : Dimension.Core T r H := ⟨bin,live,rank,N,tour,gen⟩
      let B := budget (max 2 D) k s
      DownSafe low B M → ∀ {P}, ClosedAt M T P → ∀ a, WallSize s a →
        Safe M P (Zone.extend solve C low a).val := by
  obtain ⟨i,f⟩ := range_cost h
  have x : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  obtain ⟨j,u⟩ := x.plus x
  obtain ⟨k,v⟩ := restriction_elem
  refine ⟨i+j+k,?_⟩
  intro s d q m r M T H g o side cof gen ht solve N bin live rank tour low C B run P hP a ha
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

  exact Safe.merge (run _ (Restrict.binary _ _ a.row T) red table (hP.restrict _ _ _))

theorem ranked_safe (D : Nat) (a : Nat) :
    ∃ k, ∀ {s d q r i} {T : Table D (d+1) q} (g : Strong T) (o : Fin q),
      max 2 D ≤ i → d+1 ≤ D → TableSize s T →
      ∀ (rank : Bound T (r+1)) (bin : Rank.Binary (system T)),
      let H := (data T (Scheme.paths (clockPaths D)) g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d+1) (Scheme.paths (clockPaths D))
      let N := network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (live : SideLeaves T) (lower : Lower D (d+1) r),
        (∀ b, s ≤ b → LowerWidth lower b (budget i a b)) →
        ∀ {M P}, ClosedAt M T P → DownSafe lower (budget i k s) M → Shield D (budget i k s) M →
        Backed M P solve
          (rankedSiblings solve bin g side cof rank lower
            (fun p x e => ⟨p,x,live p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
            N tour (positive N) (boundary solve rank N tour bin gen live lower)) := by

  obtain ⟨k,f⟩ := projection_safe D
  obtain ⟨p,z⟩ := boundary_cost (via_limit D)
  obtain ⟨j,b⟩ := boundary_safe (via_limit D)
  obtain ⟨u,w⟩ := charged_layers k p a D
  refine ⟨u+j,?_⟩
  intro s d q r i T g o di ds ht rank bin H side cof gen solve N tour live lower run M P hP lo sh
  let R := iterate (layer D k (chargesAt D i p a)) (d+1) (budget (max 2 D) k s)
  have ru : R ≤ budget i u s := w di ds
  have big : R ≤ budget i (u+j) s :=
    Nat.le_trans ru (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have sr : s ≤ R := by
    suffices ∀ n, s ≤ iterate (layer D k (chargesAt D i p a)) n (budget (max 2 D) k s) from this _
    intro n
    induction n with
    | zero => exact LinearBVASS.grow ..
    | succ n ih => rw [iterate_succ_right]; exact Nat.le_trans ih (layer_ge ..)
  refine f g o bin (Nat.le_of_succ_le ds) ht side cof gen tour (positive N) _ rank lower _
    (chargesAt D i p a) ?_ ?_ hP (lo.down big) ?_ (sh.down big)
  · intro b sb q V bv rv table y
    have inc : b ≤ budget (max 2 D) p b := LinearBVASS.grow ..
    exact (run _ (Nat.le_trans sb inc) V bv rv (table.up inc) y).up (Nat.le_add_left ..)
  · intro b sb
    exact z g o (ht.up sb) rank bin side cof gen tour live lower
      (run _ (Nat.le_trans sb (LinearBVASS.grow ..)))
  exact b g o (ht.up sr) rank bin side cof gen tour live lower
    (lo.down (Nat.le_trans (mono di (Nat.le_refl _) (Nat.le_refl R)) (subsequent j ru))) hP

end AckermannBVASS.ClockTM

