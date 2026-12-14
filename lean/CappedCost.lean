import PreserveProgram
namespace AckermannBVASS.Inventory
open Rows Dimension Restore Joint.Effective.Geometric LinearBVASS

def copyBound (s : Nat) :=
  s+(2+s+(1+s*s*s)+(4*s*(1+s*s*s)+1))^(12*2^s)

theorem copy_limit {T : Table D (d+1) q} (a : TableSize s T) :
    Restore.cap T (Reindex.threshold T) ≤ copyBound s := by
  have v := loss_size a
  have g : Reindex.threshold T ≤ 4*s*(1+s*s*s)+1 := by
    have := a.states
    unfold Reindex.threshold; width_mono
  have := a.states
  unfold Restore.cap cutoff copyBound
  apply Nat.le_trans (Nat.sub_le ..)
  apply Nat.le_trans _ (Nat.le_add_left ..)
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) a.dim)))

theorem capped_width {T : Table D (d+1) q} (a : TableSize s T)
    (bin : Rank.Binary (system T)) (rank : Bound T r) {down : Lower D d r}
    (run : LowerWidth down (copySize s) t) (l : Restore.cap T b ≤ s) (p : Fin q) :
    Width (s+deleteSize (s+t)) (restore (capped T b bin rank down) p) := by
  let B := Restore.cap T b
  let f := Arity.number (indices q B)
  have count : (indices q B).length+1 ≤ s*(s+1)+1 := by
    apply Nat.succ_le_succ
    apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (n := B+1) ?_)
    · rw [List.length_finRange]; exact Nat.mul_le_mul a.states (Nat.succ_le_succ l)
    intro i; simp
  unfold restore
  apply Width.up (Width.union _ _ (s := deleteSize (s+t)) ?_)
  · rw [List.length_finRange]; exact Nat.add_le_add_right a.dim _
  intro j _
  apply Width.up (Width.union _ _ (s := insertSize (s+t)) ?_)
  · rw [List.length_finRange]; unfold deleteSize; omega
  intro v _
  have h := run _ (Reindex.binary _ _ f (projected_binary T bin j B))
    (copy_rank j (read_indices (p,v)) rank) (copy_table a j l f count) (f (p,v))
  exact insert_width j (Nat.le_trans (Nat.le_of_succ_le a.dim) (Nat.le_add_right ..))
    (Nat.le_trans a.ambient (Nat.le_add_right ..)) (by omega) (h.up (Nat.le_add_left ..))

theorem capped_cost : ∃ k, ∀ {D d q s r t} {T : Table D (d+1) q}
    (bin : Rank.Binary (system T)) (rank : Bound T r) {down : Lower D d r},
    TableSize s T → LowerWidth down (budget 2 k s) t →
    ∀ p, Width (budget 2 k (budget 2 k s+t))
      (restore (capped T (Reindex.threshold T) bin rank down) p) := by
  have x : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  have v : Elementary id copyBound := by unfold copyBound; elem_nat
  obtain ⟨i,f⟩ := v.plus (copy_elem.compose (p := copyBound) v)
  have w : Elementary id (fun s => s+deleteSize s) := by
    unfold deleteSize insertSize Scheme.mergeSize; elem_nat
  obtain ⟨j,g⟩ := w
  refine ⟨i+j,?_⟩
  intro D d q s r t T bin rank down a h p
  have u := Nat.le_trans (f s) (mono (Nat.le_refl _) (Nat.le_add_right i j) (Nat.le_refl _))
  have b := Nat.le_trans (Nat.le_add_right ..) u
  have c := Nat.le_trans (Nat.le_add_left ..) u
  have h' : LowerWidth down (copySize (copyBound s)) t :=
    fun V bin rank a => h V bin rank (a.up c)
  have inc : s ≤ copyBound s := Nat.le_add_right ..
  apply (capped_width (a.up inc) bin rank h' (copy_limit a) p).up
  exact Nat.le_trans (Nat.add_le_add_right (Nat.le_add_right _ t) _)
    (Nat.le_trans (g _) (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.add_le_add_right b _)))
end AckermannBVASS.Inventory
