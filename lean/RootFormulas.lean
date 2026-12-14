import RankRecursion
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


def rootFormulas (ok : ScaleOK D k) : Reindex.Engine D D :=
  fun T bin => rankSolver ok (clockPaths D) (seededSteps D) D (Nat.le_refl _) D
    T bin (Dimension.ambient T)

def reachabilityProgram (ok : ScaleOK D k) : Pipeline.Algorithms D where
  solve := Family.solver (pathsWithClock D)
  split := fun T bin => Reindex.completeSplit (rootFormulas ok T bin)

theorem reachability_program_correct (ok : ScaleOK D k) (w : List Bool) :
    Pipeline.run (reachabilityProgram ok) w = true ↔ Encoding.language (some D) w :=
  Pipeline.correct _ _

theorem root_formula_width (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ l, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D-1) (budget (2*D-2) l s)) ((rootFormulas ok T bin).form p) := by
  obtain ⟨l,u⟩ := (rank_solver_width (P := clockPaths D) (via_limit D) hd ok
    (seeded_pass_all hd) (Nat.le_refl D) (by omega) (Nat.le_refl D)).2 rfl hd
  refine ⟨l,?_⟩
  intro s q T bin ht p
  rw [show 2*D-1 = D+(D-2)+1 by omega,show 2*D-2 = D+(D-2) by omega]
  exact u s T bin (Dimension.ambient T) ht p

theorem exists_root_formulas_with_width_bound (hd : 2 ≤ D) :
    ∃ (engine : Reindex.Engine D D) (l : Nat),
      ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, (∀ x, ((engine T bin).form p).atVec x ↔ Reach (system T) p x) ∧
        Width (F (2*D-1) (budget (2*D-2) l s)) ((engine T bin).form p) := by
  obtain ⟨k,ok⟩ := scale_exists hd
  obtain ⟨l,h⟩ := root_formula_width hd ok
  exact ⟨rootFormulas ok,l,fun {_ _ _} bin ht p => ⟨(rootFormulas ok _ bin).spec p,h bin ht p⟩⟩

theorem reachability_program_bound_of_simulation (hd : 2 ≤ D) (ok : ScaleOK D k) (sim : Simulation (reachabilityProgram ok)) :
    InFWithIteratedPadding (2*D-1) (Encoding.language (some D)) := reachability_bound_of_implementation hd sim.implementation

end AckermannBVASS.Joint.Effective.Geometric
