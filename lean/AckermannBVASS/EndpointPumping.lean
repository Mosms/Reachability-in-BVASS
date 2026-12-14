import AckermannBVASS.CycleTours

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

def mask (keep : Fin d → Bool) (x : Effect d) : Effect d :=
  fun i => if keep i then x i else 0

theorem mask_add (keep : Fin d → Bool) (x y : Effect d) :
    mask keep (addEffect x y) = addEffect (mask keep x) (mask keep y) := by
  funext j
  by_cases h : keep j = true <;> simp [mask,h,addEffect]

theorem mask_of_scale (keep : Fin d → Bool) (n : Nat) (x : Effect d) :
    mask keep (scaleEffect n x) = scaleEffect n (mask keep x) := by
  funext j
  by_cases h : keep j = true <;> simp [mask,h,scaleEffect]

theorem mask_effect (keep : Fin d → Bool) (w : List (Effect d)) :
    wordEffect (w.map (mask keep)) = mask keep (wordEffect w) := by
  induction w with
  | nil => funext j; simp [wordEffect,mask]
  | cons a w ih =>
    rw [List.map_cons,wordEffect_cons,wordEffect_cons,mask_add,ih]

theorem mask_magnitude_le (keep : Fin d → Bool) (w : List (Effect d)) :
    wordMagnitude (w.map (mask keep)) ≤ wordMagnitude w := by
  have edge (a : Effect d) : edgeMagnitude (mask keep a) ≤ edgeMagnitude a := by
    unfold edgeMagnitude
    have point (j : Fin d) : (mask keep a j).natAbs ≤ (a j).natAbs := by
      by_cases h : keep j = true <;> simp [mask,h]
    have compare (js : List (Fin d)) :
        (js.map (fun j => (mask keep a j).natAbs)).sum ≤ (js.map fun j => (a j).natAbs).sum := by
      induction js with
      | nil => exact Nat.le_refl _
      | cons j js ih => exact Nat.add_le_add (point j) ih
    simpa [List.finRange,Function.comp_def] using compare (List.finRange d)
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih => exact Nat.add_le_add (edge a) ih

theorem Trace.mask {u v : Effect d} {w : List (Effect d)} (run : Trace u w v)
    (keep : Fin d → Bool) : Trace (mask keep u) (w.map (mask keep)) (mask keep v) := by
  induction run with
  | nil h =>
    exact .nil (fun j => by by_cases m : keep j = true <;> simp [AckermannBVASS.mask,m,h j])
  | @cons x a w y guards rest ih =>
    apply Trace.cons
    · intro j
      by_cases m : keep j = true <;> simp [AckermannBVASS.mask,m,guards j]
    · rw [← mask_add]
      exact ih

/-- Repeat a pump whose net effect is nonnegative on the retained coordinates. -/
theorem repeat_masked {x : Effect d} (pump : List (Effect d)) (keep : Fin d → Bool)
    (live : Trace (mask keep x) (pump.map (mask keep))
      (addEffect (mask keep x) (mask keep (wordEffect pump))))
    (grows : ∀ j, 0 ≤ mask keep (wordEffect pump) j) (n : Nat) :
    Trace (mask keep x) ((copyWord pump n).map (mask keep))
      (addEffect (mask keep x) (scaleEffect n (mask keep (wordEffect pump)))) := by
  induction n with
  | zero =>
    have eq : addEffect (mask keep x) (scaleEffect 0 (mask keep (wordEffect pump))) =
        mask keep x := by funext j; simp [addEffect,scaleEffect]
    rw [eq]
    exact .nil live.start_nonneg
  | succ n ih =>
    have twice := ih.translate grows
    have all := live.append twice
    have eq : addEffect (addEffect (mask keep x) (scaleEffect n (mask keep (wordEffect pump))))
        (mask keep (wordEffect pump)) =
      addEffect (mask keep x) (scaleEffect (n+1) (mask keep (wordEffect pump))) := by
      funext j
      simp [addEffect,scaleEffect,Int.natCast_succ,Int.add_mul,Int.add_assoc]
    rw [eq] at all
    rw [copyWord,List.map_append]
    exact all

/-- Boundary coordinates are funded by a pump. The remaining coordinates
    are funded by a sufficiently large multiple of the input direction. -/
theorem lift_masked_suffix (w : List (Effect d)) (x : Vec d) (u : Vec d) (B : Nat)
    (keep : Fin d → Bool) (zero_eq : ∀ j, keep j = true ↔ u j = 0)
    (r : Trace (mask keep (intVec x)) (w.map (mask keep))
      (mask keep (addEffect (intVec x) (wordEffect w))))
    (endB : ∀ j, keep j = true → (B : Int) ≤ addEffect (intVec x) (wordEffect w) j) :
    ∀ n ≥ B+wordMagnitude w, ∃ y : Vec d,
      Trace (intVec (add x (nsmul n u))) w (intVec y) ∧ (∀ j, B ≤ y j) := by
  intro n large
  let start := intVec (add x (nsmul n u))
  have safe : prefixSafe start w := by
    intro p s eq j
    by_cases h : keep j = true
    · have hz := (zero_eq j).mp h
      have on := r.prefixSafe (p.map (mask keep)) (s.map (mask keep))
        (by rw [eq,List.map_append]) j
      rw [mask_effect] at on
      simp [mask,h,intVec] at on
      simpa [start,intVec,add,nsmul,hz] using on
    · have uPos : 1 ≤ u j := by
        by_cases hu : u j = 0
        · exact False.elim (h ((zero_eq j).mpr hu))
        · omega
      have funding : n ≤ n*u j := by
        simpa using Nat.mul_le_mul_left n uPos
      have lower := Int.le_natAbs (a := -(wordEffect p j))
      rw [Int.natAbs_neg] at lower
      have abs := wordEffect_abs_le p j
      have bigW : wordMagnitude p ≤ wordMagnitude w := by
        rw [eq,wordMagnitude_append]
        exact Nat.le_add_right ..
      dsimp [start,intVec,add,nsmul]
      omega
  have endLarge (j : Fin d) : (B : Int) ≤ addEffect start (wordEffect w) j := by
    by_cases h : keep j = true
    · have hz := (zero_eq j).mp h
      simpa [start,addEffect,intVec,add,nsmul,hz] using endB j h
    · have uPos : 1 ≤ u j := by
        by_cases hu : u j = 0
        · exact False.elim (h ((zero_eq j).mpr hu))
        · omega
      have funding : n ≤ n*u j := by
        simpa using Nat.mul_le_mul_left n uPos
      have lower := Int.le_natAbs (a := -(wordEffect w j))
      rw [Int.natAbs_neg] at lower
      have abs := wordEffect_abs_le w j
      dsimp [start,intVec,add,addEffect,nsmul]
      omega
  let y : Vec d := fun j => (addEffect start (wordEffect w) j).toNat
  have yEq : intVec y = addEffect start (wordEffect w) := by
    funext j
    exact Int.toNat_of_nonneg (by have := endLarge j; omega)
  refine ⟨y,?_ ,?_⟩
  · rw [yEq]
    exact Trace.of_prefixSafe safe
  · intro j
    have h := congrFun yEq j
    have t := endLarge j
    change (y j : Int) = _ at h
    omega

theorem masked_trace_from_budget (keep : Fin d → Bool) (w : List (Effect d)) (x : Effect d)
    (on : ∀ j, keep j = true → (wordMagnitude w : Int) ≤ x j) :
    Trace (mask keep x) (w.map (mask keep)) (mask keep (addEffect x (wordEffect w))) := by
  induction w generalizing x with
  | nil =>
    have eq : addEffect x (wordEffect []) = x := by funext j; simp [wordEffect,addEffect]
    rw [eq]
    exact .nil (fun j => by
      by_cases h : keep j = true
      · have lower : 0 ≤ x j := on j h
        simp [mask,h,lower]
      · simp [mask,h])
  | cons a w ih =>
    have init (j : Fin d) : 0 ≤ mask keep x j := by
      by_cases h : keep j = true
      · have lower := on j h
        simp [mask,h]
        omega
      · simp [mask,h]
    have tail := ih (addEffect x a) (fun j hj => by
      have lower := on j hj
      have mag := edge_abs_le a j
      have neg := Int.le_natAbs (a := -(a j))
      rw [Int.natAbs_neg] at neg
      have cEq : wordMagnitude (a::w) = edgeMagnitude a+wordMagnitude w := rfl
      rw [cEq,Int.natCast_add] at lower
      simp only [addEffect]
      omega)
    have eq : addEffect (addEffect x a) (wordEffect w) = addEffect x (wordEffect (a::w)) := by
      rw [wordEffect_cons]
      funext j
      simp [addEffect,Int.add_assoc]
    rw [eq,mask_add keep x a] at tail
    exact .cons init tail

/-- The forward part of the endpoint pumping argument. The walk depends on the
    requested buffer, while its number of repetitions is independent of n. -/
theorem endpoint_pump_fixed {E : Q → Q → Effect d → Prop} {p s o : Q} {x v u : Vec d}
    {first pump last : List (Effect d)} (startWalk : EffectWalk E p s first)
    (beginRun : Trace (intVec x) first (intVec v))
    (pumpWalk : EffectWalk E s s pump) (endWalk : EffectWalk E s o last)
    (funding : ∀ j, u j = 0 → wordMagnitude pump ≤ v j)
    (growth : ∀ j, u j = 0 → 0 < wordEffect pump j) (B : Nat) :
    ∃ w, EffectWalk E p o w ∧ ∃ N : Nat, ∀ n ≥ N, ∃ y : Vec d,
      Trace (intVec (add x (nsmul n u))) w (intVec y) ∧ ∀ j, B ≤ y j := by
  let I : Fin d → Bool := fun j => decide (u j = 0)
  have zeroI (j : Fin d) : I j = true ↔ u j = 0 := by simp [I]
  let M := B+wordMagnitude last
  let w := first++copyWord pump M++last
  have before := beginRun.mask I
  have forPump (j : Fin d) (hj : I j = true) : (wordMagnitude pump : Int) ≤ intVec v j :=
    Int.ofNat_le.mpr (funding j ((zeroI j).mp hj))
  have once := masked_trace_from_budget I pump (intVec v) forPump
  rw [mask_add] at once
  have grow (j : Fin d) : 0 ≤ mask I (wordEffect pump) j := by
    by_cases h : I j = true
    · have ge := (growth j ((zeroI j).mp h))
      simp [mask,h]
      omega
    · simp [mask,h]
  have repeated := repeat_masked pump I once grow M
  let endOfPump := addEffect (intVec v) (scaleEffect M (wordEffect pump))
  have maskedEndEq : addEffect (mask I (intVec v)) (scaleEffect M (mask I (wordEffect pump))) =
      mask I endOfPump := by dsimp only [endOfPump]; rw [mask_add,mask_of_scale]
  rw [maskedEndEq] at repeated
  have endHigh (j : Fin d) (hj : I j = true) : (M : Int) ≤ endOfPump j := by
    have positive := growth j ((zeroI j).mp hj)
    have bound := Int.mul_le_mul_of_nonneg_left (by omega : (1 : Int) ≤ wordEffect pump j)
      (Int.natCast_nonneg M)
    rw [Int.mul_one] at bound
    have nonneg := Int.natCast_nonneg (v j)
    dsimp [endOfPump,intVec,addEffect,scaleEffect]
    omega
  have ready (j : Fin d) (hj : I j = true) : (wordMagnitude last : Int) ≤ endOfPump j := by
    have hq := endHigh j hj
    dsimp [M] at hq
    omega
  have endTrace := masked_trace_from_budget I last endOfPump ready
  have projected := (before.append repeated).append endTrace
  have effectEq : addEffect endOfPump (wordEffect last) = addEffect (intVec x) (wordEffect w) := by
    have startEq := beginRun.output
    dsimp only [w]
    rw [wordEffect_append,wordEffect_append,copyWord_effect]
    funext j
    have firstEq := congrFun startEq j
    dsimp [endOfPump,addEffect] at firstEq ⊢
    omega
  rw [effectEq] at projected
  have projected' : Trace (mask I (intVec x)) (w.map (mask I))
      (mask I (addEffect (intVec x) (wordEffect w))) := by
    simpa only [w,List.map_append] using projected
  have endpoint (j : Fin d) (hj : I j = true) :
      (B : Int) ≤ addEffect (intVec x) (wordEffect w) j := by
    rw [← effectEq]
    have loss := wordEffect_abs_le last j
    have neg := Int.le_natAbs (a := -(wordEffect last j))
    rw [Int.natAbs_neg] at neg
    have high := endHigh j hj
    dsimp [M] at high
    dsimp [addEffect]
    omega
  exact ⟨w,(startWalk.append (pumpWalk.copyWord M)).append endWalk,
    B+wordMagnitude w,lift_masked_suffix w x u B I zeroI projected' endpoint⟩

end AckermannBVASS
