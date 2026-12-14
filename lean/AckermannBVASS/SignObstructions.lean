import AckermannBVASS.GradeProjection

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

private theorem nonnegative_sum (l : List Int) (h : ∀ a ∈ l, 0 ≤ a) : 0 ≤ l.sum := by
  induction l with
  | nil => exact Int.le_refl _
  | cons a xs ih => exact Int.add_nonneg (h a (by simp)) (ih (fun a ha => h a (by simp [ha])))

private theorem sum_ge_member (l : List Int) (h : ∀ a ∈ l, 0 ≤ a) {b : Int} (hb : b ∈ l) :
    b ≤ l.sum := by
  induction l with
  | nil => cases hb
  | cons a xs ih =>
    obtain ha | hm := List.mem_cons.mp hb
    · subst b
      have rest := nonnegative_sum xs (fun a ha => h a (by simp [ha]))
      simp only [List.sum_cons]
      omega
    · have aa := h a (by simp)
      have rf := ih (fun a ha => h a (by simp [ha])) hm
      simp only [List.sum_cons]
      omega

theorem grade_ge_coordinate (h x : Effect d) (r : Fin d)
    (nonnegRow : ∀ j, 0 ≤ h j) (nonnegX : ∀ j, 0 ≤ x j) (positive : 0 < h r) :
    x r ≤ grade h x := by
  have terms : ∀ a ∈ (List.ofFn fun j => x j*h j), 0 ≤ a := by
    intro a ha
    obtain ⟨j,eq⟩ := List.mem_ofFn.mp ha
    rw [← eq]
    exact Int.mul_nonneg (nonnegX j) (nonnegRow j)
  have inSum := sum_ge_member _ terms (List.mem_ofFn.mpr ⟨r,rfl⟩)
  have coord := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ h r) (nonnegX r)
  rw [Int.mul_one] at coord
  exact Int.le_trans coord inSum

/-- A nonnegative separating row with nonpositive closed effects bounds the
    selected coordinate throughout a path by its initial row value and the
    cost of the return to the initial state. -/
theorem left_sign_bounded {E : Q → Q → Effect d → Prop} {p q : Q} {w : List (Effect d)}
    {x y : Vec d} (walk : EffectWalk E p q w) (run : Trace (intVec x) w (intVec y))
    (h : Effect d) (j : Fin d) (nonneg : ∀ i, 0 ≤ h i) (pos : 0 < h j)
    (closed : ∀ r c, EffectWalk E r r c → grade h (wordEffect c) ≤ 0)
    (returns : Q → List (Effect d)) (returnPath : ∀ r, EffectWalk E r p (returns r))
    (C : Int) (B : Nat) (initial : grade h (intVec x) ≤ C)
    (uniform : ∀ r, C-grade h (wordEffect (returns r)) ≤ (B : Int)) :
    boundedCounter j B x w := by
  intro u v cut
  obtain ⟨r,pre,post⟩ := walk.split_at_length u v cut
  have budget := uniform r
  have ce := closed p _ (pre.append (returnPath r))
  rw [wordEffect_append,grade_add] at ce
  let z := addEffect (intVec x) (wordEffect u)
  have hZ (i : Fin d) : 0 ≤ z i := run.prefixSafe u v cut i
  have smaller := grade_ge_coordinate h z j nonneg hZ pos
  dsimp only [z] at smaller
  rw [grade_add] at smaller
  simp only [addEffect,intVec] at smaller
  omega

/-- Dual row bound from the right endpoint. -/
theorem right_sign_bounded {E : Q → Q → Effect d → Prop} {p q : Q} {w : List (Effect d)}
    {x y : Vec d} (walk : EffectWalk E p q w) (run : Trace (intVec x) w (intVec y))
    (h : Effect d) (j : Fin d) (nonneg : ∀ i, 0 ≤ h i) (pos : 0 < h j)
    (closed : ∀ r c, EffectWalk E r r c → 0 ≤ grade h (wordEffect c))
    (returns : Q → List (Effect d)) (returnPath : ∀ r, EffectWalk E q r (returns r))
    (C : Int) (B : Nat) (final : grade h (intVec y) ≤ C)
    (uniform : ∀ r, C+grade h (wordEffect (returns r)) ≤ (B : Int)) :
    boundedCounter j B x w := by
  intro u v cut
  obtain ⟨r,pre,post⟩ := walk.split_at_length u v cut
  have budget := uniform r
  have ce := closed r _ (post.append (returnPath r))
  rw [wordEffect_append,grade_add] at ce
  let z := addEffect (intVec x) (wordEffect u)
  have hZ (i : Fin d) : 0 ≤ z i := run.prefixSafe u v cut i
  have smaller := grade_ge_coordinate h z j nonneg hZ pos
  have total := run.output
  rw [cut,wordEffect_append] at total
  have ht : grade h (intVec y) = grade h z + grade h (wordEffect v) := by
    rw [total]
    simp only [grade_add,z,Int.add_assoc]
  dsimp only [z] at ht
  dsimp only [z,addEffect,intVec] at smaller
  omega

theorem bounded_counter_ends {x y : Vec d} {w : List (Effect d)} {j : Fin d} {B : Nat}
    (run : Trace (intVec x) w (intVec y)) (bound : boundedCounter j B x w) :
    x j ≤ B ∧ y j ≤ B := by
  have first := bound [] w rfl
  have last := bound w [] (List.append_nil w).symm
  have eq := congrFun run.output j
  simp only [intVec,addEffect] at eq
  constructor
  · simpa [wordEffect] using first
  · omega

/-- A path known to stay within a bound on one coordinate is represented
    exactly by the projected ordinary VASS. -/
theorem OrdinaryVASS.bounded_path_reduce (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (B : Nat)
    (p q : Fin V.states) (x y : Vec (d+1)) :
    (∃ w, EffectWalk V.edge p q w ∧ Trace (intVec x) w (intVec y) ∧ boundedCounter j B x w) ↔
    ∃ (_ : x j ≤ B) (_ : y j ≤ B),
      Path (V.projectBounded j B).graph (packState (p,⟨x j,by omega⟩)) (dropCoordinate j x)
        (packState (q,⟨y j,by omega⟩)) (dropCoordinate j y) := by
  constructor
  · rintro ⟨w,walk,run,bound⟩
    obtain ⟨hx,hy⟩ := bounded_counter_ends run bound
    exact ⟨hx,hy,(V.projectBounded_path j B _ _ _ _).mpr (delete_coordinate j B walk run bound hx hy)⟩
  · rintro ⟨hx,hy,pw⟩
    obtain ⟨w,walk,run,bound⟩ := restore_coordinate j B ((V.projectBounded_path j B _ _ _ _).mp pw)
    exact ⟨w,walk,by simpa only [insert_drop] using run,by simpa only [insert_drop] using bound⟩

end AckermannBVASS
