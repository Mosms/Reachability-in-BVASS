import CappedRank
namespace AckermannBVASS.Dimension
open Rows Rank Reindex Restore Arity

def indices (q B : Nat) :=
  (List.finRange q).flatMap fun p => (List.finRange (B+1)).map (Prod.mk p)

theorem read_indices (p x : Fin q × Fin (B+1)) :
    readState (indices q B) p (number (indices q B) x) = x := by
  rcases x with ⟨r,v⟩
  exact read_num p (List.mem_flatMap.mpr
    ⟨r,List.mem_finRange _,List.mem_map.mpr ⟨v,List.mem_finRange _,rfl⟩⟩)

variable (T : Table D (d+1) q) (b : Nat) (bin : Binary (system T))
    (rank : Bound T r) (down : Lower D d r)

def cappedAnswer (j : Fin (d+1)) : Answer D (projectRules j (cap T b) (labelsOf T)) := by
  let B := cap T b
  let f := number (indices q B)
  let dim' := projectRules_dim (dim T) j B
  let valid := Reindex.binary _ dim' f (projected_binary T bin j B)
  refine ⟨fun p => (down (copyAt T j B f) valid (copy_rank j (read_indices p) rank)).form (f p),?_⟩
  intro p x
  exact ((down _ valid (copy_rank j (read_indices p) rank)).spec _ _).trans
    (indexed_spec _ dim' f (readState _ p) (read_indices p) p x)

def capped : FamilyAt D d q (cap T b) :=
  fun j => (cappedAnswer T b bin rank down j).form

theorem capped_correct (solve : Unary.Solver D (d+1))
    (fail : Height.cover solve T p (fun _ => b) = false) (x : Vec (d+1)) :
    (restore (capped T b bin rank down) p).atVec x ↔ Reach (system T) p x := by
  have loss : maxNegative (S := labelledSystem (labelsOf T)) (Height.loss T) := by
    rw [same]; exact Height.loss_bound T
  have no : ∀ y, Reach (labelledSystem (labelsOf T)) p y → ¬ ∀ j, b ≤ y j := by
    rw [same]
    intro y hy large
    have h := (Height.cover_spec solve T p (fun _ => b)).mpr ⟨y,hy,large⟩
    exact Bool.noConfusion (fail.symm.trans h)
  rw [restore_spec,← same T,projection_of_failed_cover (by unfold Height.loss; omega) loss no]
  apply exists_congr
  intro j
  exact and_congr_right fun _ => (cappedAnswer T b bin rank down j).exactAt _ _
end AckermannBVASS.Dimension
