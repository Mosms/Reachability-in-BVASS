import WidthRules
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Height

variable {T : Table D d q}

theorem TableSize.up (h : TableSize s T) (l : s ≤ t) : TableSize t T :=
  ⟨Nat.le_trans h.dim l,Nat.le_trans h.ambient l,Nat.le_trans h.states l,
    Nat.le_trans h.rows l,fun _ m => Nat.le_trans (h.arity _ m) l,
    fun _ m j => Nat.le_trans (h.updates _ m j) l,fun _ m => (h.labels _ m).up l⟩

theorem loss_size (h : TableSize s T) : Height.loss T ≤ 1+s*s*s := by
  apply Nat.add_le_add_left
  let L := T.flatMap fun t => List.ofFn (fun j => (t.1.update j).natAbs)
  have l : L.length ≤ s*s := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ h.rows)
    apply PlaneRank.flat_bound
    intro a; rw [List.length_ofFn]; exact h.dim
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  change L.sum ≤ L.length*s
  conv => lhs; rw [← show L.map id = L by simp]
  apply PlaneRank.sum_map
  intro a m
  obtain ⟨t,u,g⟩ := List.mem_flatMap.mp m
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp g
  exact h.updates _ u j

def maxHeight (s : Nat) := (2+s+(1+s*s*s)+s)^(12*2^s)

theorem bound_size (h : TableSize s T) (b : Vec d) (u : norm b ≤ s) :
    Height.bound T b ≤ maxHeight s := by
  have v := loss_size h
  have w := h.states
  unfold Height.bound maxHeight
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h.dim)))

theorem max_height : Elementary id maxHeight := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold maxHeight; elem_nat

def maxWidth (s : Nat) := (stepWidth s s s+s+1)^(s+1)
def aboveWidth (s : Nat) := maxWidth s+(s+s*2+1+0+actionCost s s s)+postCost s

theorem max_width : Elementary id maxWidth := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold maxWidth stepWidth actionCost postCost mergeSize; elem_nat

theorem above_width : Elementary id aboveWidth := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y := max_width
  unfold aboveWidth actionCost postCost mergeSize; elem_nat

macro "width_mono" : tactic =>
  `(tactic| repeat' first | exact Nat.le_refl _ | assumption | apply Nat.succ_le_succ | apply Nat.add_le_add | apply Nat.mul_le_mul)

theorem roots_size (h : TableSize s T) (l : H ≤ s) (p : Fin q) :
    Width (maxWidth s) (roots T H p) := by
  unfold maxWidth
  apply (roots_width h H p).up
  apply Nat.le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ l))
  apply Nat.pow_le_pow_left
  have := h.dim
  have := h.ambient
  unfold stepWidth postCost actionCost mergeSize
  width_mono

theorem above_size (h : TableSize s T) (l : H ≤ s) (p : Fin q) (b : Vec d) (u : norm b ≤ s) :
    Width (aboveWidth s) (above (roots T H p) b) := by
  have a : ∀ i, (negEffect (intVec b) i).natAbs ≤ s := fun i => by
    simpa [negEffect,intVec] using Nat.le_trans (norm_covers _ i) u
  apply ((roots_size h l p).post ((point_size (D := D) (zero d)
    (norm_upper _ (fun _ => Nat.le_refl 0))).action a)).up
  have := h.dim
  have := h.ambient
  unfold aboveWidth actionCost postCost mergeSize; width_mono

theorem cover_input : ∃ k, ∀ {s D d q} {T : Table D d q}, TableSize s T →
    ∀ (p : Fin q) (b : Vec d), norm b ≤ s →
    FormSize (budget 2 k s) (above (roots T (Height.bound T b) p) b) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a := x.plus max_height
  have y := above_width.compose (p := fun s => s+maxHeight s) a
  obtain ⟨k,g⟩ := (LinearBVASS.fixed 2).power y
  refine ⟨k,?_⟩
  intro s D d q T h p b l
  have v : Height.bound T b ≤ s+maxHeight s := Nat.le_trans (bound_size h b l) (Nat.le_add_left ..)
  have z := above_size (h.up (Nat.le_add_right s (maxHeight s))) v p b (Nat.le_trans l (Nat.le_add_right ..))
  have t := z.size
  exact ⟨Nat.le_trans t.count (g s),fun _ m => Fits.up (t.clauses _ m) (g s)⟩
end AckermannBVASS.Joint.Effective.Geometric
