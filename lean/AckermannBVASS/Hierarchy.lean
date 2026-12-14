import Lean

namespace AckermannBVASS

def iterate (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iterate f k (f x)

@[simp] theorem iterate_zero (f : Nat → Nat) (x : Nat) : iterate f 0 x = x := rfl

theorem iterate_succ_right (f : Nat → Nat) (k x : Nat) :
    iterate f (k+1) x = f (iterate f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

theorem iterate_add (f : Nat → Nat) (a b x : Nat) :
    iterate f (a+b) x = iterate f b (iterate f a x) := by
  induction a generalizing x with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add]
    exact ih (f x)

theorem iterate_mono_arg (f : Nat → Nat) (hf : ∀ {x y}, x ≤ y → f x ≤ f y)
    (k : Nat) {x y : Nat} (h : x ≤ y) : iterate f k x ≤ iterate f k y := by
  induction k generalizing x y with
  | zero => exact h
  | succ k ih => exact ih (hf h)

theorem iterate_ge_add (f : Nat → Nat) (hf : ∀ x, x+1 ≤ f x)
    (k x : Nat) : x+k ≤ iterate f k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    exact Nat.le_trans (by have := hf x; omega) (ih (f x))

theorem iterate_mono_count (f : Nat → Nat) (hf : ∀ x, x+1 ≤ f x)
    {a b : Nat} (hab : a ≤ b) (x : Nat) : iterate f a x ≤ iterate f b x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [iterate_add]
  exact Nat.le_trans (Nat.le_add_right _ _) (iterate_ge_add f hf _ _)

def F : Nat → Nat → Nat
  | 0, n => n+1
  | i+1, n => iterate (F i) (n+1) n

def Fomega (n : Nat) : Nat := F (n+1) n

theorem F_ge_succ (i n : Nat) : n+1 ≤ F i n := by
  induction i generalizing n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    exact Nat.le_trans (by omega : n+1 ≤ n+(n+1)) (iterate_ge_add _ ih _ _)

theorem F_ge_twice (i n : Nat) : 2*n+1 ≤ F (i+1) n := by
  exact Nat.le_trans (by omega : 2*n+1 ≤ n+(n+1)) (iterate_ge_add _ (F_ge_succ i) _ _)

theorem F_arg_mono (i : Nat) {x y : Nat} (h : x ≤ y) : F i x ≤ F i y := by
  induction i generalizing x y with
  | zero => exact Nat.succ_le_succ h
  | succ i ih =>
    exact Nat.le_trans (iterate_mono_arg _ (fun h => ih h) _ h)
      (iterate_mono_count _ (F_ge_succ i) (Nat.succ_le_succ h) _)

theorem F_level_succ (i n : Nat) : F i n ≤ F (i+1) n := by
  exact iterate_mono_count (F i) (F_ge_succ i) (by omega : 1 ≤ n+1) n

theorem F_level_mono {i j : Nat} (h : i ≤ j) (n : Nat) : F i n ≤ F j n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (F_level_succ ..)

theorem F_diagonal {i s n : Nat} (hi : i ≤ n+1) (hs : s ≤ n) :
    F i s ≤ Fomega n :=
  Nat.le_trans (F_arg_mono i hs) (F_level_mono hi n)

/-- The iteration inequality in Appendix A, with the same constants. -/
theorem block_iterations (k t : Nat) :
    iterate (F k) (3*t+2) t ≤ iterate (F (k+1)) 2 t := by
  have h : 3*t+2 ≤ (t+1)+(F (k+1) t+1) := by
    have := F_ge_twice k t
    omega
  calc
    _ ≤ iterate (F k) ((t+1)+(F (k+1) t+1)) t :=
      iterate_mono_count _ (F_ge_succ k) h _
    _ = iterate (F (k+1)) 2 t := by rw [iterate_add]; rfl

/-- Pointwise resource accounting for a sequence with a common step bound. -/
theorem sequence_clock (f : Nat → Nat) (mono : ∀ {a b}, a ≤ b → f a ≤ f b)
    (s : Nat → Nat) (h : ∀ j < n, s (j+1) ≤ f (s j)) : s n ≤ iterate f n (s 0) := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [iterate_succ_right]
    exact Nat.le_trans (h _ (by omega)) (mono (ih fun j hj => h j (by omega)))

/-- The number of components is charged to the initial resource. Traversing
    them increases the fast-growing level by just one. -/
theorem component_clock (i k s : Nat) (resources : Nat → Nat)
    (length : k ≤ s) (initial : resources 0 ≤ s)
    (localBound : ∀ j < k, resources (j+1) ≤ F i (resources j)) :
    resources k ≤ F (i+1) s := by
  calc
    _ ≤ iterate (F i) k (resources 0) := sequence_clock _ (fun h => F_arg_mono _ h) _ localBound
    _ ≤ iterate (F i) k s := iterate_mono_arg _ (fun h => F_arg_mono _ h) _ initial
    _ ≤ F (i+1) s := iterate_mono_count _ (F_ge_succ _) (by omega : k ≤ s+1) _

def recursionLevel (base overhead depth : Nat) : Nat := base + (depth+1)*(overhead+1)

theorem recursionLevel_pays {base overhead k j : Nat} (h : j < k) :
    recursionLevel base overhead j + overhead+1 ≤ recursionLevel base overhead k := by
  unfold recursionLevel
  have sizes := Nat.mul_le_mul_right (overhead+1) (show j+1+1 ≤ k+1 by omega)
  rw [Nat.add_mul] at sizes
  omega

/-- A block of lower-dimensional processing, possibly followed by one step
    removing a maximal-dimensional copy. -/
inductive PhaseClock (h k : Nat) : Nat → Nat → Nat → Prop where
  | last : out ≤ iterate (F k) 2 input → PhaseClock h k 0 input out
  | next : middle ≤ iterate (F k) 2 input → after ≤ F h middle →
      PhaseClock h k n after out → PhaseClock h k (n+1) input out

theorem PhaseClock.bound {h k n s t : Nat} (level : h ≤ k)
    (clock : PhaseClock h k n s t) : t ≤ iterate (F k) (3*n+2) s := by
  induction clock with
  | last h => exact h
  | @next middle input after n out h₁ h₂ _ ih =>
    have afterBound : after ≤ iterate (F k) 3 input := by
      rw [show 3 = 2+1 by decide,iterate_succ_right]
      exact Nat.le_trans h₂ (Nat.le_trans (F_level_mono level _)
        (F_arg_mono k h₁))
    calc
      _ ≤ iterate (F k) (3*n+2) after := ih
      _ ≤ iterate (F k) (3*n+2) (iterate (F k) 3 input) :=
        iterate_mono_arg _ (fun h => F_arg_mono _ h) _ afterBound
      _ = iterate (F k) (3*(n+1)+2) input := by
        rw [← iterate_add, show 3+(3*n+2)=3*(n+1)+2 by omega]

theorem PhaseClock.block_bound {h k n s t : Nat} (level : h ≤ k)
    (topSteps : n ≤ s) (clock : PhaseClock h k n s t) :
    t ≤ iterate (F (k+1)) 2 s :=
  Nat.le_trans (clock.bound level) (Nat.le_trans
    (iterate_mono_count _ (F_ge_succ k) (by omega : 3*n+2 ≤ 3*s+2) _)
    (block_iterations k s))

end AckermannBVASS
