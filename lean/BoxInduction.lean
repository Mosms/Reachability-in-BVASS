import BoxPump
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open SideLayers
variable {T : Table D d q} {P : Fin q → Vec d → Prop} {p r : Fin q} {solve : Unary.Solver D d}

theorem wave_protected (hd : 2 ≤ D) (ok : ScaleOK D k) (le : d+1 ≤ D)
    {low : Lower D d 1} (g : BoxSafetyAtLevel D low) :
    BoxSafetyAtLevel D (waveSolve ok le (Family.solver (via D)) low) := by
  obtain ⟨i,f⟩ := fork_safe hd
  obtain ⟨j,v⟩ := copies_safe g hd
  refine ⟨i+j,?_⟩
  intro s B sh q T bin rank ht P cl
  unfold waveSolve
  apply cl.waves_safe
  intro p x cut
  obtain ⟨a,_,u⟩ := Cut.union cut
  cases a with
  | false => exact cl.height _ _ _ u
  | true =>
    simp only [↓reduceIte] at u
    unfold startBank at u
    split at u
    · split at u
      · revert u
        apply f 0 _ rank bin _ ht cl
        exact sh.down (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
      obtain ⟨_,m,_⟩ := Cut.union u
      contradiction
    exact v bin rank ht cl (sh.down (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))) p x u

theorem rank_one_solver_box_safety (hd : 2 ≤ D) (ok : ScaleOK D k) (le : d ≤ D) :
    BoxSafetyAtLevel D (rankOneSolver k ok (clockPaths D) d le) := by
  induction d with
  | zero =>
    obtain ⟨i,f⟩ := height_solid D
    refine ⟨i,?_⟩
    intro s B sh q T bin rank ht P cl p x cut
    have z := (f ht (sh.down (mono hd (Nat.le_refl _) (Nat.le_refl _)))).2 p
      (zero 0) (norm_upper _ (fun _ => Nat.zero_le _))
    simp only [rankOneSolver,Reindex.atZero] at cut
    split at cut
    · rename_i h
      unfold Height.cover at h
      obtain ⟨y,e⟩ := Option.isSome_iff_exists.mp h
      rw [show x = add (zero 0) y from funext fun j => Fin.elim0 j]
      exact cl.above (z.pick e)
    obtain ⟨_,m,_⟩ := Cut.union cut
    contradiction
  | succ d ih => exact wave_protected hd ok le (ih (Nat.le_of_succ_le le))

theorem cap_protected {r : Nat} (f : ∀ r, Lower D d r)
    (h : BoxSafetyAtLevel i (f (min r d))) : BoxSafetyAtLevel i (Preserve.capLower f r) := by
  by_cases le : r ≤ d
  · rw [Nat.min_eq_left le] at h
    obtain ⟨a,u⟩ := h
    refine ⟨a,?_⟩
    intro s B sh q T b rank ht
    simp only [Preserve.capLower,le,ite_true]
    exact u sh T b rank ht
  rw [Nat.min_eq_right (by omega)] at h
  obtain ⟨a,u⟩ := h
  refine ⟨a,?_⟩
  intro s B sh q T b rank ht
  simp only [Preserve.capLower,le,ite_false]
  exact u sh T b (Dimension.ambient T) ht


theorem rank_solver_box_safety {r : Nat} (hd : 2 ≤ D) (ok : ScaleOK D k)
    (le : d ≤ D) (lo : 1 ≤ r) (hi : r ≤ d) :
    BoxSafetyAtLevel (D+(r-1)) (rankSolver ok (clockPaths D) (seededSteps D) d le r) ∧
    (r = d → 2 ≤ d → BoxSafetyAtNextLevel (D+(r-2)) (rankSolver ok (clockPaths D) (seededSteps D) d le r)) := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    induction r with
    | zero => omega
    | succ r prev =>
      cases r with
      | zero => exact ⟨rank_one_solver_box_safety hd ok le,by omega⟩
      | succ r =>
        let i := D+r
        let solve := Family.solver (d := d+1) (via D)
        let low := rankSolver ok (clockPaths D) (seededSteps D) d (Nat.le_of_succ_le le)
        let fb : Reindex.Engine D d := fun V b => low d V b (Dimension.ambient V)
        let go := solveByRank solve le (Preserve.capLower low) (seededSteps D le solve fb) (rankOneSolver k ok (clockPaths D) (d+1) le)
        have safe : BoxSafetyAtLevel i (go (r+1)) := (prev (by omega) (by omega)).1
        have h := via_limit D
        have pass : PreservesWidth (clockPaths D) (seededSteps D) := seeded_pass_all hd
        have smaller : WidthAtLevel i (go (r+1)) :=
          (rank_solver_width h hd ok pass le (r := r+1) (by omega) (by omega)).1
        have di : max 2 D ≤ i := by unfold i; omega
        obtain ⟨b,good⟩ := seeded_safe hd le fb (go (r+1)) (by omega) di smaller safe
        obtain ⟨a,localBound⟩ := pass le fb (go (r+1)) (by omega) (by unfold i; omega) smaller
        let down : Lower D d (r+2) := Preserve.capLower low (r+2)
        have downBound : WidthAtLevel (D+(min (r+2) d-1)) down := by
          apply cap_control
          exact (rank_solver_width h hd ok pass (Nat.le_of_succ_le le) (by omega) (by omega)).1
        have downSafe : BoxSafetyAtLevel (D+(min (r+2) d-1)) down := by
          apply cap_protected
          exact (ih (Nat.le_of_succ_le le) (by omega) (by omega)).1
        constructor
        · exact solve_rank_box_safety hd le di localBound (b := b) good (downBound.up (show D+(min (r+2) d-1) ≤ i+1 by unfold i; omega))
            (downSafe.up (show D+(min (r+2) d-1) ≤ i+1 by unfold i; omega))
        intro eq _
        exact solve_rank_box_safety_at_next_level hd le di localBound (b := b) good (downBound.up (by omega)) (downSafe.up (by omega))


end AckermannBVASS.ClockTM
