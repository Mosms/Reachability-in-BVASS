import Reindex

namespace AckermannBVASS.Reindex
open Rank Rows Pipeline Relations Trees Strata

def finish (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    (bin : Binary (system T)) (data : Split T) : Full T where
  form := compile solve le T data.free (mix solve (system T) data.free data.extra).get
  spec := compile_correct solve le bin data.sound data.free (fun _ _ => Iff.rfl)
    (mix_cover solve (system T) data.free data.extra data.cover)

def completeSplit (A : Full T) : Split T where
  free := A.form
  extra := []
  sound p x := (A.spec p x).mp
  cover := by
    intro k p x t no
    exact False.elim (no ((A.spec p x).mpr (Rank.sound (fun u v => (A.spec u v).mp) t)))

def atZero (solve : Unary.Solver D 0) (T : Table D 0 q) : Full T where
  form p := if Height.cover solve T p (zero 0) then Form.trivial D 0 else empty D 0 q p
  spec := by
    intro p x
    split
    · rename_i h
      obtain ⟨v,hv,_⟩ := (Height.cover_spec ..).mp h
      have : x = v := funext fun i => Fin.elim0 i
      rw [this]
      exact iff_of_true (Form.trivial_ok ..) hv
    · rename_i h
      simp only [empty,Form.union_spec,List.not_mem_nil,false_and,exists_false,false_iff]
      intro reach
      exact h ((Height.cover_spec ..).mpr ⟨x,reach,fun j => Fin.elim0 j⟩)

def threshold (T : Table D d q) := 4*q*Height.loss T+1

def large (solve : Unary.Solver D d) (T : Table D d q) (p : Fin q) :=
  Height.cover solve T p (fun _ => threshold T)

def projected (solve : Unary.Solver D (d+1)) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T)) (fail : ∀ p, large solve T p = false) :
    Full T where
  form := Restore.restore (Restore.copies T (threshold T) bin (lower low))
  spec p := Restore.correct T (threshold T) bin solve (lower low) (fail p)

abbrev Active (D : Nat) :=
  ∀ {d q}, d+1 ≤ D → (T : Table D (d+1) q) → Binary (system T) → grading T = none →
    (∃ p x, Reach (system T) p x ∧ dominates x (fun _ => threshold T)) → Split T

def prepareStep (solve : Unary.Solver D (d+1)) (act : Active D)
    (le : d+1 ≤ D) (low : Engine D d) (T : Table D (d+1) q) (bin : Binary (system T)) :
    Split T := by
  match hg : grading T with
  | some g => exact gradedSplit T solve le bin g hg
  | none =>
    by_cases hit : (List.finRange q).any (large solve T) = true
    · apply act le T bin hg
      obtain ⟨p,_,h⟩ := List.any_eq_true.mp hit
      exact ⟨p,(Height.cover_spec ..).mp h⟩
    · exact completeSplit (projected solve low T bin (fun p =>
        Bool.eq_false_iff.mpr (fun h => hit (List.any_eq_true.mpr ⟨p,List.mem_finRange _,h⟩))))

def engine (paths : Scheme.Nonzero D) (act : Active D) :
    (d : Nat) → d ≤ D → Engine D d
  | 0,_ => fun T _ => atZero (Family.solver (Scheme.paths paths)) T
  | d+1,le => fun T bin =>
    let solve := Family.solver (d := d+1) (Scheme.paths paths)
    finish solve le T bin (prepareStep solve act le (engine paths act d (Nat.le_of_succ_le le)) T bin)

def top (paths : Scheme.Nonzero D) (act : Active D) :
    (d : Nat) → d ≤ D → ∀ {q} (T : Table D d q), Binary (system T) → Split T
  | 0,_ => fun T _ => completeSplit (atZero (Family.solver (Scheme.paths paths)) T)
  | d+1,le => fun T bin =>
    prepareStep (Family.solver (Scheme.paths paths)) act le
      (engine paths act d (Nat.le_of_succ_le le)) T bin

def pipeline (paths : Scheme.Nonzero d) (act : Active d) : Algorithms d where
  solve := Family.solver (Scheme.paths paths)
  split := top paths act d (Nat.le_refl _)

theorem pipeline_correct (paths : Scheme.Nonzero d) (act : Active d) (w : List Bool) :
    Pipeline.run (pipeline paths act) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ w

end AckermannBVASS.Reindex
