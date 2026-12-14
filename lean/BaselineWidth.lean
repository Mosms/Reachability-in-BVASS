import PatternCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}

theorem zero_width {P : Scheme.Nonzero D} {steps : Branches D} (_hd : 2 ≤ D)
    (le : 0 ≤ D) (r : Nat) : WidthAtLevel D (Preserve.engine P steps 0 le r) := by
  refine ⟨1,?_⟩
  intro s q T bin rank ht p
  have h : D+0+1 ≤ budget D 1 s := by
    have := ht.ambient
    exact Nat.le_trans (by omega) (F_ge_succ D s)
  change Width _ ((Reindex.atZero _ T).form p)
  unfold Reindex.atZero
  dsimp only
  split
  · exact (trivial_size _ _).up h
  exact empty_width _ _

theorem one_control (hd : 2 ≤ D) (le : d ≤ D) :
    WidthAtLevel (D+1) (Preserve.engine (clockPaths D) (seededSteps D) d le 1) := by
  induction d with
  | zero => exact (zero_width hd le _).up (Nat.le_succ _)
  | succ d ih =>
    let P : Scheme.Nonzero D := clockPaths D
    let steps : Branches D := seededSteps D
    let low := Preserve.engine P steps d (Nat.le_of_succ_le le)
    have down : WidthAtLevel (D+1) (Preserve.capLower low 1) := by
      apply cap_control
      cases d with
      | zero => exact (zero_width hd _ _).up (Nat.le_succ _)
      | succ d => exact ih (Nat.le_of_succ_le le)
    have paths : PathLimit (Scheme.paths P) := via_limit D
    obtain ⟨k,g⟩ := one_width paths
    have branch : LocalWidth (SideLayers.one (Family.solver (Scheme.paths P)) le) D k := by
      intro s q T bin strong live cof pair rank ht p
      exact (g le bin strong live cof pair rank ht p).up
        (mono (Nat.max_le.mpr ⟨hd,Nat.le_refl _⟩) (Nat.le_refl _) (Nat.le_refl _))
    exact solve_rank_width paths le (Nat.max_le.mpr ⟨hd,Nat.le_refl _⟩) branch down

theorem seeded_pass_all (hd : 2 ≤ D) : PreservesWidth (clockPaths D) (seededSteps D) :=
  seeded_pass (via_limit D) hd (seeded_rays (via_limit D) (high_rank D))

theorem unconditional_width (hd : 2 ≤ D) :
    ∃ k, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D) (budget (2*D-1) k s))
        ((seededEngine D D (Nat.le_refl _) T bin).form p) := by
  obtain ⟨k,u⟩ := (index_induction (P := clockPaths D) (via_limit D) hd (Nat.le_succ D)
    (one_control hd) (seeded_pass_all hd) (Nat.le_refl _) (by omega) (Nat.le_refl _)).2 rfl hd
  refine ⟨k,?_⟩
  intro s q T bin ht p
  rw [show 2*D-1 = D+1+(D-2) by omega,show 2*D = D+1+(D-2)+1 by omega]
  exact u s T bin (Dimension.ambient T) ht p
end AckermannBVASS.Joint.Effective.Geometric
