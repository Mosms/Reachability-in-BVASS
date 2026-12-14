import PaletteWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS Rank

variable {T : Table D d q} {Z : Fin q → Vec d → Prop}
variable {C : Rank.Palette (grammar (system T) Z) m}


def preprocessing (s : Nat) := extensionSize s + (s+s*2+1+s) + s + s*s +
  (s+(leafWidth s+s+postCost s)) + (s+(s+s+postCost s)) + (12+s*15)^s*spare s

theorem prep_elem : Elementary id preprocessing := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have := extension_elem
  unfold preprocessing spare leafWidth linkSize pairWidth actionCost postCost mergeSize
  elem_nat

theorem subsequent (j : Nat) (h : b ≤ budget i k s) :
    budget i j b ≤ budget i (k+j) s := by
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) h

theorem compile_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m} {T : Table D d q} {Z : Fin q → Vec d → Prop}
      {C : Rank.Palette (grammar (system T) Z) m} {A : Sets D d q},
      TableSize s T → (∀ p, Width s (A p)) → m ≤ s → (∀ j, norm (C j).base ≤ s) →
      (∀ j, (C j).modulus ≤ s) → ∀ (le : d ≤ D) p,
        Width (budget (max 2 D) k s) (Rows.compile (Family.solver paths) le T A C p) := by
  obtain ⟨k,w⟩ := unary_width h
  obtain ⟨j,u⟩ := prep_elem
  let i := max 2 D
  have cost : ∀ s, preprocessing s ≤ budget i j s := fun s =>
    Nat.le_trans (u s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨k+j+j+k+j+j,?_⟩
  intro s d q m T Z C A a v ms bs ls le p
  let U := budget i k s
  let V := budget i (k+j) s
  let W := budget i (k+j+j+k) s
  let R := budget i (k+j+j+k+j) s
  have su : s ≤ U := LinearBVASS.grow ..
  have uv : preprocessing U ≤ V := Nat.le_trans (cost U) (subsequent _ (Nat.le_refl _))
  have sv : s ≤ V := LinearBVASS.grow ..
  have vw : V ≤ W := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have wr : preprocessing W ≤ R := Nat.le_trans (cost W) (subsequent _ (Nat.le_refl _))
  have sr : s ≤ R := LinearBVASS.grow ..
  have us : U ≤ V := by unfold preprocessing at uv; omega
  have ww : W ≤ R := by unfold preprocessing at wr; omega
  have large : s ≤ W := Nat.le_trans sv vw
  let solve := Family.solver (d := d) paths
  let I := applyTo (Unary.compile solve (singles T) le) (Rows.seed T A)
  have init : ∀ z, Width V (I z) := by
    intro z
    apply Width.up (apply_width (w (table_rows a).1 le a.ambient a.states)
      (seed_width (a.up su) (fun t => (v t).up su)) z)
    have := Nat.le_trans a.states su
    have := Nat.le_trans a.dim su
    have pc : postCost d ≤ postCost U := by unfold postCost mergeSize; width_mono
    change q+(leafWidth U+U+postCost d) ≤ V
    unfold preprocessing at uv; omega
  have ext : ∀ {L : Unary.Input D d q}, UnaryRows (extensionSize V) L →
      ∀ y z, Width W (Unary.compile solve L le y z) := by
    have se : s ≤ extensionSize V := by unfold extensionSize; omega
    intro L el y z
    apply Width.up (w el le (Nat.le_trans a.ambient se) (Nat.le_trans a.states se) y z)
    apply subsequent
    apply Nat.le_trans _ (subsequent j (Nat.le_refl (budget i (k+j) s)))
    exact Nat.le_trans (by unfold preprocessing; omega) (cost V)
  have jmat := ext (extension_size (a.up sv) init)
  have fmat : ∀ y z, Width W (Unary.compile solve (frozenRows T C) le y z) := by
    apply ext
    apply side_size (a.up sv) _ (Nat.le_trans ms sv)
    intro z
    apply Width.up (point_size _ (bs z))
    have := a.ambient
    have := a.dim
    unfold preprocessing at uv; omega
  have cut : Rank.limit C ≤ R := by
    unfold Rank.limit
    apply Nat.le_trans (PlaneRank.sum_map _ _ (n := W) (fun j _ =>
      Nat.le_trans (Nat.sub_le ..) (Nat.le_trans (ls j) large)))
    rw [List.length_finRange]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans ms large))
      (by unfold preprocessing at wr; omega)
  apply Width.up (tree_width (a.up sr) (Nat.le_trans ms sr) cut
    (fun y z => (fmat y z).up ww) (fun z => (init z).up (Nat.le_trans vw ww)) _ (Rank.limit C) p)
  · apply Nat.le_trans _ (subsequent j (Nat.le_refl R))
    apply Nat.le_trans _ (cost R)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) cut))
      (Nat.le_add_left ..)
  intro z
  apply Width.up (apply_width jmat init z)
  have := Nat.le_trans a.states large
  have := Nat.le_trans a.dim large
  have pc : postCost d ≤ postCost W := by unfold postCost mergeSize; width_mono
  unfold preprocessing at wr; omega
end AckermannBVASS.Joint.Effective.Geometric
