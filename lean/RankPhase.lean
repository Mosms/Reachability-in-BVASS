import PhaseWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS

def WidthAtLevel (i : Nat) (f : Lower D d r) :=
  ∃ k, ∀ s, LowerWidth f s (budget i k s)

def WidthAtNextLevel (i : Nat) (f : Lower D d r) :=
  ∃ k, ∀ s, LowerWidth f s (F (i+1) (budget i k s))

theorem WidthAtLevel.up {f : Lower D d r} (h : WidthAtLevel i f) (l : i ≤ j) : WidthAtLevel j f := by
  obtain ⟨k,g⟩ := h
  exact ⟨k,fun s {_} T b r a p => (g s T b r a p).up (mono l (Nat.le_refl _) (Nat.le_refl _))⟩

theorem WidthAtNextLevel.control {f : Lower D d r} (h : WidthAtNextLevel i f) : WidthAtLevel (i+1) f := by
  obtain ⟨k,g⟩ := h
  refine ⟨k+1,fun s {_} T b r a p => (g s T b r a p).up ?_⟩
  unfold budget; rw [iterate_succ_right]
  exact F_arg_mono _ (mono (Nat.le_succ _) (Nat.le_refl _) (Nat.le_refl _))

theorem copies_paid {low : Lower D d r} (h : WidthAtLevel i low) (di : 2 ≤ i) :
    ∃ k, ∀ {s q} {T : Table D (d+1) q} (bin : Rank.Binary (system T)) (rank : Bound T r),
      TableSize s T → ∀ p, Width (budget i k s)
        (Restore.restore (capped T (Reindex.threshold T) bin rank low) p) := by
  obtain ⟨a,f⟩ := h
  obtain ⟨b,g⟩ := capped_cost
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨c,u⟩ := x.plus x
  refine ⟨b+a+c+b,?_⟩
  intro s q T bin rank ht p
  let B := budget 2 b s
  let C := budget i a B
  have bc : B ≤ C := LinearBVASS.grow ..
  apply (g bin rank ht (f _) p).up
  unfold budget
  rw [iterate_add (F i) (b+a+c),iterate_add (F i) (b+a),iterate_add (F i) b]
  apply mono di (Nat.le_refl _)
  apply Nat.le_trans (Nat.add_le_add_right bc C)
  exact Nat.le_trans (u C) (mono di (Nat.le_refl _)
    (mono (Nat.le_refl _) (Nat.le_refl _) (mono di (Nat.le_refl _) (Nat.le_refl _))))

theorem solve_rank_width_at_next_level {paths : Family.Paths D} (h : PathLimit paths) (le : d+1 ≤ D)
    {branch : BranchAt D d r} {low : Lower D d r} (di : max 2 D ≤ i)
    (localBound : LocalWidth branch i a) (down : WidthAtLevel i low) :
    WidthAtNextLevel i (Preserve.solveRank (Family.solver paths) le branch low) := by
  obtain ⟨k,f⟩ := phase_list h a
  obtain ⟨l,g⟩ := copies_paid down (by omega)
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,u⟩ := x.times (LinearBVASS.fixed k)
  refine ⟨l+j,?_⟩
  intro s q T bin rank ht p
  have inc : s ≤ budget i l s := LinearBVASS.grow ..
  apply (f le branch low bin rank di localBound (ht.up inc) (g bin rank ht) p).up
  have m : q*k ≤ budget i (l+j) s :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht.states) (Nat.le_trans (u s)
      (mono (by omega) (Nat.le_add_left ..) (Nat.le_refl _)))
  rw [F]
  exact mono (Nat.le_refl _) (Nat.le_succ_of_le m)
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))

theorem solve_rank_width {paths : Family.Paths D} (h : PathLimit paths) (le : d+1 ≤ D)
    {branch : BranchAt D d r} {low : Lower D d r} (di : max 2 D ≤ i)
    (localBound : LocalWidth branch i a) (down : WidthAtLevel (i+1) low) :
    WidthAtLevel (i+1) (Preserve.solveRank (Family.solver paths) le branch low) := by
  obtain ⟨k,f⟩ := phase_list h a
  obtain ⟨l,g⟩ := copies_paid down (by omega)
  refine ⟨l+k,?_⟩
  intro s q T bin rank ht p
  let B := budget (i+1) l s
  have inc : s ≤ B := LinearBVASS.grow ..
  apply (f le branch low bin rank di localBound (ht.up inc) (g bin rank ht) p).up
  unfold budget; rw [iterate_add (F (i+1)) l k]
  exact Nat.le_trans (mono (Nat.le_refl _) (Nat.mul_le_mul_right k
    (Nat.le_succ_of_le (Nat.le_trans ht.states inc))) (Nat.le_refl _)) (collapse i k B)
end AckermannBVASS.Joint.Effective.Geometric
