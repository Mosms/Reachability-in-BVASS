import Normalize
import PlaneOutput
namespace AckermannBVASS.Joint.Effective

theorem active_reverse {V : OrdinaryVASS d} (h : active V) : active V.reversed := by
  intro j
  obtain ⟨p,w,path,ne⟩ := h j
  have eq : V.reversed.edge = reverseEdges V.edge :=
    funext fun i => funext fun j => funext fun a => propext (V.reversed_edge i j a)
  refine ⟨p,reverseWord w,by rw [eq]; exact path.reverse_walk,?_⟩
  rw [wordEffect_reverseWord]
  simp [negEffect,ne]

theorem active_decrease {V : OrdinaryVASS (d+1)} (h : active V) (ok : Rank V r)
    (j : Fin (d+1)) (B : Nat) :
    nextRank V j r < r ∧ Rank (V.projectBounded j B) (nextRank V j r) := by
  have live : Visible V j := h j
  have pos := (projected_drop j B ok live).1
  refine ⟨?_,next_ok j B ok⟩
  unfold nextRank
  split
  · rename_i eq
    exact False.elim (((inert_spec ..).mp eq) live)
  omega

def normalizedPaths (D : Nat) : Scheme.Nonzero D := by
  intro n P L _ _
  exact (normalized P (L.map liftTest)).rewriteTo (by simp [solution,tests,Family.joint,liftTest])

def normalizedEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  Dimension.engine (normalizedPaths D)
    (SideLayers.useOne (Patterns.branches (Inventory.generate (normalizedPaths D))
      (Executable.make (Scheme.paths (normalizedPaths D))))) d le

def program (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (Scheme.paths (normalizedPaths d))
  split := fun T bin => Reindex.completeSplit (normalizedEngine d d (Nat.le_refl _) T bin)

theorem program_correct (d : Nat) (w : List Bool) :
    Pipeline.run (program d) w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _

theorem agrees (d : Nat) (w : List Bool) :
    Pipeline.run (program d) w = LinearBVASS.decideWord d w := by
  exact Bool.eq_iff_iff.mpr ((program_correct d w).trans (LinearBVASS.decideWord_correct d w).symm)

end AckermannBVASS.Joint.Effective
