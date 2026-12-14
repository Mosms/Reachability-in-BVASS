import LocalGrade
namespace AckermannBVASS.Preserve
open Dimension Rank Rows Relations Trees Strata Pipeline Reindex Component

def compute (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Lower D d r)
    (T : Table D (d+1) q) (bin : Binary (system T)) (rank : Bound T r) (p : Fin q) (A : Sets D (d+1) q)
    (known : Known solve T p A) : At T p := by
  let U := component solve T p A
  have ub : Binary (system U) := binary solve T p A bin
  let g := localGrade solve T p
  match hg : U.all (fun t => respects g t.1) with
  | true => exact liftAt known ⟨levels U solve le (g p) p,
      Strata.correct U solve le ub g (respects_grade U hg) p⟩
  | false =>
    match hit : large solve T p with
    | false =>
      exact ⟨Restore.restore (capped T (threshold T) bin rank low) p,
        capped_correct T (threshold T) bin rank low solve hit⟩
    | true =>
      have f := local_fork known bin hg
      have cof : Cofinal (system U) p := by
        obtain ⟨w⟩ := f
        exact cofinal_here known w hit
      exact liftAt known (core solve le branch U ub (localized known rank) p (connected known) f cof)

def stage (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Lower D d r)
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
      Preserve.compute solve le branch low T bin rank p prev.form
        (fun s lt => prev.spec s (by omega))
    ⟨fun p => if h : (preds (edges solve T) p).length ≤ k+1 then
        (next p h).form else prev.form p,
     by intro p h x; rw [dite_eq_left h]; exact (next p h).spec x⟩

def solveRank (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (branch : BranchAt D d r) (low : Lower D d r) : Lower D (d+1) r := by
  intro q T bin rank
  let A := Preserve.stage solve le branch low T bin rank q
  exact ⟨A.form,fun p => A.spec p (size _ p)⟩

def inductionRank (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (low : ∀ r, Lower D d r) (step : ∀ r, BranchStep D d r) : (r : Nat) → Lower D (d+1) r
  | 0 => Preserve.solveRank solve le impossible (low 0)
  | r+1 =>
    let recCall : Lower D (d+1) r := inductionRank solve le low step r
    Preserve.solveRank solve le (fun T bin st leaf cof pair rank =>
      step r T bin st leaf cof pair rank recCall) (low (r+1))

def capLower (f : ∀ r, Lower D d r) (r : Nat) : Lower D d r :=
  if r ≤ d then f r else fun T bin _ => f d T bin (ambient T)

def engine (paths : Scheme.Nonzero D) (steps : Branches D) :
    (d : Nat) → d ≤ D → ∀ r, Lower D d r
  | 0,_ => fun _ {_} T _ _ => atZero (Family.solver (Scheme.paths paths)) T
  | d+1,le =>
    let solve : Unary.Solver D (d+1) := Family.solver (Scheme.paths paths)
    let low := engine paths steps d (Nat.le_of_succ_le le)
    let fallback : Engine D d := fun V bin => low d V bin (ambient V)
    Preserve.inductionRank solve le (capLower low) (steps le solve fallback)

end AckermannBVASS.Preserve
