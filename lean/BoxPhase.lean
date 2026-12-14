import BoxCompact
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

def LocalSafe (branch : BranchAt D d r) (i b : Nat) :=
  ∀ {u C}, Shield D (budget i b u) C → BranchSafe branch u C

theorem phases_safe (hd : 2 ≤ D) (a b : Nat) :
    ∃ k, ∀ {i s d q r} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (branch : BranchAt D d r) (low : Lower D d r)
      (bin : Rank.Binary (system T)) (rank : Bound T r),
      max 2 D ≤ i → LocalWidth branch i a → LocalSafe branch i b → TableSize s T →
      (∀ p, Width s (Restore.restore (capped T (Reindex.threshold T) bin rank low) p)) →
      ∀ {B P}, ClosedAt B T P → Safe B P (Restore.restore (capped T (Reindex.threshold T) bin rank low)) → Shield D (budget i (q*k) s) B → Safe B P
        ((Preserve.solveRank (Family.solver (via D)) le branch low T bin rank).form) := by

  obtain ⟨j,z⟩ := levels_safe hd
  obtain ⟨m,f⟩ := core_safe hd b
  obtain ⟨v,w⟩ := phase_width (via_limit D) a
  have xx : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,g⟩ := xx.plus xx
  let k := l+j+m+v
  refine ⟨k,?_⟩
  intro i s d q r T le branch low bin rank di run good ht cap B P cl back sh
  let solve := Family.solver (d := d+1) (via D)
  let A n := (Preserve.stage solve le branch low T bin rank n).form
  suffices aux : ∀ n, Shield D (budget i (n*k) s) B →
      (∀ p, Width (budget i (n*k) s) (A n p)) ∧ Safe B P (A n) from (aux q sh).2
  intro n
  induction n with
  | zero =>
    refine fun _ => ⟨fun p => empty_width p _,?_⟩
    intro p x h
    obtain ⟨_,m,_⟩ := Cut.union h
    contradiction
  | succ n ih =>
    rw [Nat.succ_mul]
    intro big
    let R := budget i (n*k) s
    have inc : s ≤ R := LinearBVASS.grow ..
    have grow := mono (Nat.le_refl i) (Nat.le_add_right (n*k) k) (Nat.le_refl s)
    obtain ⟨prev,safe⟩ := ih (big.down grow)
    unfold budget at big ⊢
    rw [iterate_add] at big ⊢
    constructor
    · intro p
      unfold A; rw [Preserve.stage]; dsimp only; split
      · exact (w le branch low bin rank p _ _ di run (ht.up inc) prev
          (fun p => (cap p).up inc)).up (mono (Nat.le_refl i) (show v ≤ k by unfold k; omega) (Nat.le_refl R))
      exact (prev p).up (LinearBVASS.grow ..)
    intro p x h
    unfold A at h; rw [Preserve.stage] at h; dsimp only at h
    split at h
    · have hu := component_size solve (ht.up inc) prev p
      have cu : ClosedAt B (Component.component solve T p (A n)) P := cl.moreLeaves safe _ _
      have cost : R+R ≤ budget i l R := Nat.le_trans (g R)
        (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
      unfold Preserve.compute at h; dsimp only at h; split at h
      · have u : Component.localGrade solve T p p ≤ 1 := by unfold Component.localGrade; split <;> decide
        exact z hu le u cu (big.down (Nat.le_trans (mono (show D ≤ i by omega) (Nat.le_refl j) cost)
          (Nat.le_trans (subsequent j (Nat.le_refl (budget i l R)))
            (mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _))))) _ _ h
      split at h
      · exact back _ _ h
      simp only [Component.liftAt] at h
      revert h
      apply f le branch _ _ _ _ _ _ di good hu cu
      exact big.down (Nat.le_trans (subsequent m cost)
        (mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)))
    exact safe _ _ h

end AckermannBVASS.ClockTM

