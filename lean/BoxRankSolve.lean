import BoxCopy
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

def BoxSafetyAtNextLevel (i : Nat) (f : Lower D d r) :=
  ∃ k, ∀ {s B}, Shield D (F (i+1) (budget i k s)) B → DownSafe f s B

theorem solve_rank_box_safety_at_next_level (hd : 2 ≤ D) (le : d+1 ≤ D)
    {branch : BranchAt D d r} {low : Lower D d r} (di : max 2 D ≤ i)
    (localBound : LocalWidth branch i a) (good : LocalSafe branch i b) (down : WidthAtLevel i low) (pro : BoxSafetyAtLevel i low) :
    BoxSafetyAtNextLevel i (Preserve.solveRank (Family.solver (via D)) le branch low) := by
  obtain ⟨k,f⟩ := phases_safe hd a b
  obtain ⟨l₁,g⟩ := copies_paid down (by omega)
  obtain ⟨l₂,u'⟩ := copies_safe pro (by omega)
  let l := l₁+l₂
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,u⟩ := x.times (LinearBVASS.fixed k)
  refine ⟨l+j,?_⟩
  intro s M sh q T bin rank ht P cl
  have inc : s ≤ budget i l s := LinearBVASS.grow ..
  apply f le branch low bin rank di localBound good (ht.up inc)
    (fun p => (g bin rank ht p).up (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))) cl
  · apply u' bin rank ht cl
    apply sh.down
    rw [F]; exact Nat.le_trans (mono (Nat.le_refl _) (by unfold l; omega) (Nat.le_refl _)) (LinearBVASS.grow i _ _)
  apply sh.down
  have m : q*k ≤ budget i (l+j) s :=
    Nat.le_trans (Nat.mul_le_mul_right _ ht.states) (Nat.le_trans (u s)
      (mono (by omega) (Nat.le_add_left ..) (Nat.le_refl _)))
  rw [F]
  exact mono (Nat.le_refl _) (Nat.le_succ_of_le m)
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))

theorem solve_rank_box_safety (hd : 2 ≤ D) (le : d+1 ≤ D)
    {branch : BranchAt D d r} {low : Lower D d r} (di : max 2 D ≤ i)
    (localBound : LocalWidth branch i a) (good : LocalSafe branch i b) (down : WidthAtLevel (i+1) low) (pro : BoxSafetyAtLevel (i+1) low) :
    BoxSafetyAtLevel (i+1) (Preserve.solveRank (Family.solver (via D)) le branch low) := by
  obtain ⟨k,f⟩ := phases_safe hd a b
  obtain ⟨l₁,g⟩ := copies_paid down (by omega)
  obtain ⟨l₂,u'⟩ := copies_safe pro (by omega)
  let l := l₁+l₂
  refine ⟨l+k,?_⟩
  intro s M sh q T bin rank ht P cl
  let B := budget (i+1) l s
  have inc : s ≤ B := LinearBVASS.grow ..
  apply f le branch low bin rank di localBound good (ht.up inc)
    (fun p => (g bin rank ht p).up (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))) cl
  · apply u' bin rank ht cl
    apply sh.down
    exact mono (Nat.le_refl _) (by unfold l; omega) (Nat.le_refl _)
  apply sh.down
  unfold budget; rw [iterate_add (F (i+1)) l k]
  exact Nat.le_trans (mono (Nat.le_refl _) (Nat.mul_le_mul_right k
    (Nat.le_succ_of_le (Nat.le_trans ht.states inc))) (Nat.le_refl _)) (collapse i k B)

end AckermannBVASS.ClockTM

