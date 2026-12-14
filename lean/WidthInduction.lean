import RankPhase
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS

theorem cap_control (f : ∀ r, Lower D d r)
    (h : WidthAtLevel i (f (min r d))) : WidthAtLevel i (Preserve.capLower f r) := by
  by_cases le : r ≤ d
  · rw [Nat.min_eq_left le] at h
    obtain ⟨a,u⟩ := h
    refine ⟨a,?_⟩
    intro s q T b rank ht p
    simp only [Preserve.capLower,le,ite_true]
    exact u s T b rank ht p
  rw [Nat.min_eq_right (by omega)] at h
  obtain ⟨a,u⟩ := h
  refine ⟨a,?_⟩
  intro s q T b rank ht p
  simp only [Preserve.capLower,le,ite_false]
  exact u s T b (Dimension.ambient T) ht p

def applied (step : BranchStep D d r) (low : Lower D (d+1) r) : BranchAt D d (r+1) :=
  fun T bin st leaf cof pair rank => step T bin st leaf cof pair rank low

def PreservesWidth (P : Scheme.Nonzero D) (steps : Branches D) :=
  ∀ {d i r} (le : d+1 ≤ D) (fallback : Reindex.Engine D d)
    (lower : Lower D (d+1) r), 1 ≤ r → D ≤ i → WidthAtLevel i lower →
    ∃ a, LocalWidth (applied (steps le (Family.solver (Scheme.paths P)) fallback r) lower) i a

def FirstRank (P : Scheme.Nonzero D) (steps : Branches D) :=
  ∀ {d} (le : d ≤ D), WidthAtLevel D (Preserve.engine P steps d le 1)

theorem index_induction {P : Scheme.Nonzero D} {steps : Branches D}
    (h : PathLimit (Scheme.paths P)) (hd : 2 ≤ D) (de : D ≤ E)
    (base : ∀ {d} (le : d ≤ D), WidthAtLevel E (Preserve.engine P steps d le 1))
    (pass : PreservesWidth P steps) (le : d ≤ D) (lo : 1 ≤ r) (hi : r ≤ d) :
    WidthAtLevel (E+(r-1)) (Preserve.engine P steps d le r) ∧
    (r = d → 2 ≤ d → WidthAtNextLevel (E+(r-2)) (Preserve.engine P steps d le r)) := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    induction r with
    | zero => omega
    | succ r prev =>
      by_cases zero : r = 0
      · subst r
        exact ⟨base le,by omega⟩
      let i := E+(r-1)
      let solve := Family.solver (d := d+1) (Scheme.paths P)
      let low := Preserve.engine P steps d (Nat.le_of_succ_le le)
      let fb : Reindex.Engine D d := fun V b => low d V b (Dimension.ambient V)
      let go := Preserve.inductionRank solve le (Preserve.capLower low) (steps le solve fb)
      have smaller : WidthAtLevel i (go r) := (prev (by omega) (by omega)).1
      obtain ⟨a,localBound⟩ := pass le fb (go r) (by omega) (by unfold i; omega) smaller
      let down : Lower D d (r+1) := Preserve.capLower low (r+1)
      have downBound : WidthAtLevel (E+(min (r+1) d-1)) down := by
        apply cap_control
        exact (ih (Nat.le_of_succ_le le) (by omega) (by omega)).1
      have di : max 2 D ≤ i := by unfold i; omega
      constructor
      · rw [show E+(r+1-1) = i+1 by unfold i; omega]
        exact solve_rank_width h le di localBound (downBound.up (by unfold i; omega))
      intro eq _
      rw [show E+(r+1-2) = i by unfold i; omega]
      exact solve_rank_width_at_next_level h le di localBound (downBound.up (by unfold i; omega))

theorem width_induction {P : Scheme.Nonzero D} {steps : Branches D}
    (h : PathLimit (Scheme.paths P)) (hd : 2 ≤ D) (base : FirstRank P steps)
    (pass : PreservesWidth P steps) (le : d ≤ D) (lo : 1 ≤ r) (hi : r ≤ d) :
    WidthAtLevel (D+(r-1)) (Preserve.engine P steps d le r) ∧
    (r = d → 2 ≤ d → WidthAtNextLevel (D+(r-2)) (Preserve.engine P steps d le r)) :=
  index_induction h hd (Nat.le_refl _) base pass le lo hi

theorem top_width {P : Scheme.Nonzero D} {steps : Branches D}
    (h : PathLimit (Scheme.paths P)) (hd : 2 ≤ D) (base : FirstRank P steps)
    (pass : PreservesWidth P steps) :
    ∃ k, ∀ {s q} {T : Table D D q} (bin : Rank.Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D-1) (budget (2*D-2) k s))
        ((Preserve.engine P steps D (Nat.le_refl _) D T bin (Dimension.ambient T)).form p) := by
  obtain ⟨k,u⟩ := (width_induction h hd base pass (Nat.le_refl D) (by omega)
    (Nat.le_refl D)).2 rfl hd
  refine ⟨k,?_⟩
  intro s q T bin a p
  rw [show 2*D-1 = D+(D-2)+1 by omega,show 2*D-2 = D+(D-2) by omega]
  exact u s T bin (Dimension.ambient T) a p
end AckermannBVASS.Joint.Effective.Geometric
