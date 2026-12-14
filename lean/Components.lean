import Internal

namespace AckermannBVASS.Component
open Rank Rows Relations Trees Strata Pipeline Reindex

def Connected (T : Table D d q) (p : Fin q) :=
  ∀ t ∈ T, t.1.children ≠ [] →
    Walk (system T) (q-1) p t.1.target ∧ Walk (system T) (q-1) t.1.target p

abbrev CoreSolver (D : Nat) :=
  ∀ {d q}, d+1 ≤ D → (T : Table D (d+1) q) → (p : Fin q) →
    Binary (system T) → Connected T p → Nonempty (Fork (system T) (q-1) p) →
    Cofinal (system T) p → Split T

variable {solve : Unary.Solver D d} {T : Table D d q} {p : Fin q} {A : Sets D d q}

theorem connected (known : Known solve T p A) : Connected (component solve T p A) p := by
  intro t ht ne
  rcases (mem ..).mp ht with ⟨_,_,h⟩ | ⟨_,_,rfl⟩
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨internal known a (refl ..) b,internal known b a (refl ..)⟩
  · exact False.elim (ne rfl)

theorem losses (solve : Unary.Solver D d) (T : Table D d q) (p : Fin q) (A : Sets D d q) :
    maxNegative (S := system (component solve T p A)) (Height.loss T) := by
  intro r hr j
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rcases (mem ..).mp ht with ⟨h,_,_⟩ | ⟨s,_,rfl⟩
  · exact Height.loss_bound T _ (List.mem_map.mpr ⟨t,h,rfl⟩) j
  · simp [leaf]

theorem cofinal_here (known : Known solve T p A) (f : Fork (system (component solve T p A)) n p)
    (big : large solve T p = true) : Cofinal (system (component solve T p A)) p := by
  obtain ⟨x,run,dom⟩ := (Height.cover_spec ..).mp big
  exact f.threshold (losses solve T p A) (Walk.nil (n := 0)) (complete known run (refl ..)) dom

structure At (T : Table D d q) (p : Fin q) where
  form : Form D d
  spec : ∀ x, form.atVec x ↔ Reach (system T) p x

def liftAt (known : Known solve T p A) (r : At (component solve T p A) p) : At T p where
  form := r.form
  spec x := (r.spec x).trans ⟨sound known,fun t => complete known t (refl ..)⟩

def compute (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (core : CoreSolver D) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T)) (p : Fin q) (A : Sets D (d+1) q)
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
      let data := core le U p ub (connected known) f cof
      let ans := finish solve le U ub data
      exact liftAt known ⟨ans.form p,ans.spec p⟩

structure Partial (solve : Unary.Solver D d) (T : Table D d q) (k : Nat) where
  form : Sets D d q
  spec : ∀ p, (preds (edges solve T) p).length ≤ k →
    ∀ x, (form p).atVec x ↔ Reach (system T) p x

def stage (solve : Unary.Solver D (d+1)) (le : d+1 ≤ D)
    (core : CoreSolver D) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T)) :
    (k : Nat) → Partial solve T k
  | 0 => ⟨empty D (d+1) q,by
      intro p hp
      have h := (pred_mem (edges solve T) p p).mpr (refl ..)
      have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hp)
      simp [nil] at h⟩
  | k+1 =>
    let prev := stage solve le core low T bin k
    let next := fun p (h : (preds (edges solve T) p).length ≤ k+1) =>
      compute solve le core low T bin p prev.form
        (fun s lt => prev.spec s (by omega))
    ⟨fun p => if h : (preds (edges solve T) p).length ≤ k+1 then
        (next p h).form else prev.form p,
     by intro p h x; rw [dite_eq_left h]; exact (next p h).spec x⟩

def engine (paths : Scheme.Nonzero D) (core : CoreSolver D) :
    (d : Nat) → d ≤ D → Engine D d
  | 0,_ => fun T _ => atZero (Family.solver (Scheme.paths paths)) T
  | d+1,le => fun T bin =>
    let A := stage (Family.solver (Scheme.paths paths)) le core
      (engine paths core d (Nat.le_of_succ_le le)) T bin _
    ⟨A.form,fun p => A.spec p (size _ p)⟩

def pipeline (paths : Scheme.Nonzero d) (core : CoreSolver d) : Algorithms d where
  solve := Family.solver (Scheme.paths paths)
  split := fun T bin => completeSplit (engine paths core d (Nat.le_refl _) T bin)

theorem correct (paths : Scheme.Nonzero d) (core : CoreSolver d) (w : List Bool) :
    Pipeline.run (pipeline paths core) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ w

end AckermannBVASS.Component
