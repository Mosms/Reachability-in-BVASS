import WaveBudget
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


def rankOneSolver (k : Nat) (ok : ScaleOK D k) (P : Scheme.Nonzero D) :
    (d : Nat) → d ≤ D → Lower D d 1
  | 0,_ => fun T _ _ => Reindex.atZero (Family.solver (Scheme.paths P)) T
  | d+1,le => waveSolve ok le (Family.solver (Scheme.paths P))
      (rankOneSolver k ok P d (Nat.le_of_succ_le le))

theorem rank_one_solver_width {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    (hd : 2 ≤ D) (ok : ScaleOK D k) (le : d ≤ D) : WidthAtLevel D (rankOneSolver k ok P d le) := by
  induction d with
  | zero => exact zero_width (P := P) (steps := seededSteps D) hd le 1
  | succ d ih => exact wave_control h hd ok le (ih (Nat.le_of_succ_le le))

def solveByRank (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (low : ∀ r, Lower D d r) (step : ∀ r, BranchStep D d r)
    (base : Lower D (d+1) 1) : (r : Nat) → Lower D (d+1) r
  | 0 => Preserve.solveRank solve le impossible (low 0)
  | 1 => base
  | r+2 =>
    let recCall : Lower D (d+1) (r+1) := solveByRank solve le low step base (r+1)
    Preserve.solveRank solve le (applied (step (r+1)) recCall) (low (r+2))

def rankSolver (ok : ScaleOK D k) (P : Scheme.Nonzero D) (steps : Branches D) :
    (d : Nat) → d ≤ D → ∀ r, Lower D d r
  | 0,_ => fun _ {_} T _ _ => Reindex.atZero (Family.solver (Scheme.paths P)) T
  | d+1,le =>
    let solve : Unary.Solver D (d+1) := Family.solver (Scheme.paths P)
    let low := rankSolver ok P steps d (Nat.le_of_succ_le le)
    let fallback : Reindex.Engine D d := fun V bin => low d V bin (Dimension.ambient V)
    solveByRank solve le (Preserve.capLower low) (steps le solve fallback) (rankOneSolver k ok P (d+1) le)

theorem rank_solver_width {P : Scheme.Nonzero D} {steps : Branches D}
    (h : PathLimit (Scheme.paths P)) (hd : 2 ≤ D) (ok : ScaleOK D k)
    (pass : PreservesWidth P steps) (le : d ≤ D) (lo : 1 ≤ r) (hi : r ≤ d) :
    WidthAtLevel (D+(r-1)) (rankSolver ok P steps d le r) ∧
    (r = d → 2 ≤ d → WidthAtNextLevel (D+(r-2)) (rankSolver ok P steps d le r)) := by
  induction d generalizing r with
  | zero => omega
  | succ d ih =>
    induction r with
    | zero => omega
    | succ r prev =>
      cases r with
      | zero => exact ⟨rank_one_solver_width h hd ok le,by omega⟩
      | succ r =>
        let i := D+r
        let solve := Family.solver (d := d+1) (Scheme.paths P)
        let low := rankSolver ok P steps d (Nat.le_of_succ_le le)
        let fb : Reindex.Engine D d := fun V b => low d V b (Dimension.ambient V)
        let go := solveByRank solve le (Preserve.capLower low) (steps le solve fb) (rankOneSolver k ok P (d+1) le)
        have smaller : WidthAtLevel i (go (r+1)) := (prev (by omega) (by omega)).1
        obtain ⟨a,localBound⟩ := pass le fb (go (r+1)) (by omega) (by unfold i; omega) smaller
        let down : Lower D d (r+2) := Preserve.capLower low (r+2)
        have downBound : WidthAtLevel (D+(min (r+2) d-1)) down := by
          apply cap_control
          exact (ih (Nat.le_of_succ_le le) (by omega) (by omega)).1
        have di : max 2 D ≤ i := by unfold i; omega
        constructor
        · exact solve_rank_width h le di localBound (downBound.up (show D+(min (r+2) d-1) ≤ i+1 by unfold i; omega))
        intro eq _
        exact solve_rank_width_at_next_level h le di localBound (downBound.up (by omega))

end AckermannBVASS.Joint.Effective.Geometric
