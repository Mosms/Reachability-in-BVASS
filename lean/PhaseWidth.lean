import CoreWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Trees Dimension LinearBVASS

def LocalWidth (branch : BranchAt D d r) (i a : Nat) :=
  ∀ s, BranchWidth branch s (budget i a s)

theorem phase_width {paths : Family.Paths D} (h : PathLimit paths) (a : Nat) :
    ∃ k, ∀ {i s d q r} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (branch : BranchAt D d r) (low : Lower D d r)
      (bin : Rank.Binary (system T)) (rank : Bound T r)
      (p : Fin q) (A : Sets D (d+1) q)
      (known : Component.Known (Family.solver paths) T p A),
      max 2 D ≤ i → LocalWidth branch i a → TableSize s T → (∀ p, Width s (A p)) →
      (∀ p, Width s (Restore.restore (capped T (Reindex.threshold T) bin rank low) p)) →
      Width (budget i k s) (Preserve.compute (Family.solver paths) le branch low T bin rank p A known).form := by
  obtain ⟨j,u⟩ := levels_width h
  obtain ⟨m,f⟩ := core_width h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨p,z⟩ := x.plus x
  obtain ⟨v,b⟩ := (LinearBVASS.fixed 2).plus (x.plus x)
  let k := p+m+a+v+j
  refine ⟨k,?_⟩
  intro i s d q r T le branch low bin rank o A known di run ht w cap
  let U := Component.component (Family.solver paths) T o A
  have hu : TableSize (s+s) U := component_size _ ht w o
  have big : s+s ≤ budget i p s := Nat.le_trans (z s)
    (mono (Nat.le_trans (Nat.le_max_left ..) di) (Nat.le_refl _) (Nat.le_refl _))
  unfold Preserve.compute
  dsimp only
  split
  · rename_i hg
    have l : Component.localGrade (Family.solver paths) T o o ≤ 1 := by
      unfold Component.localGrade; split <;> decide
    apply (u hu le l o).up
    apply Nat.le_trans _ (mono (Nat.le_refl _) (show p+j ≤ k by unfold k; omega) (Nat.le_refl _))
    unfold budget; rw [iterate_add (F i) p]
    exact mono di (Nat.le_refl _) big
  split
  · exact (cap o).up (LinearBVASS.grow ..)
  let B := budget (max 2 D) m (s+s)
  let C := budget i a B
  have bc : B ≤ C := LinearBVASS.grow ..
  have cc : 2+(B+C) ≤ budget i k s := by
    apply Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_right bc C) 2)
    apply Nat.le_trans (b C)
    apply Nat.le_trans _ (mono (Nat.le_refl _) (show p+m+a+v ≤ k by unfold k; omega) (Nat.le_refl _))
    unfold budget; rw [iterate_add (F i) (p+m+a),iterate_add (F i) (p+m),iterate_add (F i) p]
    exact mono (Nat.le_trans (Nat.le_max_left ..) di) (Nat.le_refl _)
      (mono (Nat.le_refl _) (Nat.le_refl _) (mono di (Nat.le_refl _) big))
  simp only [Component.liftAt]
  apply Width.up _ cc
  apply f le branch _ _ o _ _ _ hu (run B)

theorem phase_list {paths : Family.Paths D} (h : PathLimit paths) (a : Nat) :
    ∃ k, ∀ {i s d q r} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (branch : BranchAt D d r) (low : Lower D d r)
      (bin : Rank.Binary (system T)) (rank : Bound T r),
      max 2 D ≤ i → LocalWidth branch i a → TableSize s T →
      (∀ p, Width s (Restore.restore (capped T (Reindex.threshold T) bin rank low) p)) →
      ∀ p, Width (budget i (q*k) s)
        ((Preserve.solveRank (Family.solver paths) le branch low T bin rank).form p) := by
  obtain ⟨k,w⟩ := phase_width h a
  refine ⟨k,?_⟩
  intro i s d q r T le branch low bin rank di run ht cap
  suffices aux : ∀ n p, Width (budget i (n*k) s)
      ((Preserve.stage (Family.solver paths) le branch low T bin rank n).form p) from aux q
  intro n
  induction n with
  | zero => exact fun p => empty_width p _
  | succ n ih =>
    intro p
    have inc : s ≤ budget i (n*k) s := LinearBVASS.grow ..
    rw [Nat.succ_mul,Preserve.stage]
    dsimp only
    split
    · unfold budget; rw [iterate_add]
      exact w le branch low bin rank p _ _ di run (ht.up inc) ih (fun p => (cap p).up inc)
    exact (ih p).up (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
