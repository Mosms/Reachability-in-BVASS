import ReductionCore

namespace AckermannBVASS.Dimension
open Rank Rows Relations Trees Strata Pipeline Reindex Component

def compute (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T)) (rank : Bound T r) (p : Fin q) (A : Sets D (d+1) q)
    (known : Known solve T p A) : At T p := by
  let U := component solve T p A
  have ub : Binary (system U) := binary solve T p A bin
  match hg : grading U with
  | some g => exact liftAt known ⟨levels U solve le (g p) p,
      Strata.correct U solve le ub g (grading_ok U hg) p⟩
  | none =>
    match hit : large solve T p with
    | false =>
      exact ⟨Restore.restore (Restore.copies T (threshold T) bin (lower low)) p,
        Restore.correct T (threshold T) bin solve (lower low) hit⟩
    | true =>
      have f := fork known bin hg
      have cof : Cofinal (system U) p := by
        obtain ⟨w⟩ := f
        exact cofinal_here known w hit
      exact liftAt known (core solve le branch U ub (localized known rank) p (connected known) f cof)

def stage (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T)) (rank : Bound T r) :
    (k : Nat) → Partial solve T k
  | 0 => ⟨empty D (d+1) q,by
      intro p hp
      have h := (pred_mem (edges solve T) p p).mpr (refl ..)
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
      simp [nil] at h⟩
  | k+1 =>
    let prev := stage solve le branch low T bin rank k
    let next := fun p (h : (preds (edges solve T) p).length ≤ k+1) =>
      compute solve le branch low T bin rank p prev.form
        (fun s lt => prev.spec s (by omega))
    ⟨fun p => if h : (preds (edges solve T) p).length ≤ k+1 then
        (next p h).form else prev.form p,
     by intro p h x; rw [dite_eq_left h]; exact (next p h).spec x⟩

def solveRank (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Engine D d) : Lower D (d+1) r := by
  intro q T bin rank
  let A := stage solve le branch low T bin rank q
  exact ⟨A.form,fun p => A.spec p (size _ p)⟩

def impossible : BranchAt D d 0 := by
  intro q T _ strong _ all pair rank
  exact False.elim (by
    obtain ⟨p,s⟩ := pair
    have := positive_rank strong s (all p) rank
    omega)

def inductionRank (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (low : Engine D d) (step : ∀ r, BranchStep D d r) : (r : Nat) → Lower D (d+1) r
  | 0 => solveRank solve le impossible low
  | r+1 =>
    let recCall : Lower D (d+1) r := inductionRank solve le low step r
    solveRank solve le (fun T bin st leaf cof pair rank =>
      step r T bin st leaf cof pair rank recCall) low

abbrev Branches (D : Nat) := ∀ {d}, d+1 ≤ D → Unary.Solver D (d+1) → Engine D d →
  ∀ r, BranchStep D d r

def engine (paths : Scheme.Nonzero D) (steps : Branches D) :
    (d : Nat) → d ≤ D → Engine D d
  | 0,_ => fun T _ => atZero (Family.solver (Scheme.paths paths)) T
  | d+1,le => fun T bin =>
    let solve : Unary.Solver D (d+1) := Family.solver (Scheme.paths paths)
    let low : Engine D d := engine paths steps d (Nat.le_of_succ_le le)
    inductionRank solve le low (steps le solve low) (d+1) T bin (ambient T)

def pipeline (paths : Scheme.Nonzero d) (steps : Branches d) : Algorithms d where
  solve := Family.solver (Scheme.paths paths)
  split := fun T bin => completeSplit (engine paths steps d (Nat.le_refl _) T bin)

end AckermannBVASS.Dimension
