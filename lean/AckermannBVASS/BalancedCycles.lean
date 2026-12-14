import AckermannBVASS.Words

namespace AckermannBVASS

structure CycleCopies (d : Nat) where
  word : List (Effect d)
  copies : Nat

namespace CycleCopies

def effect (c : CycleCopies d) : Effect d := wordEffect c.word

def countAt (N t : Nat) (c : CycleCopies d) : Nat := t*c.copies/N

def fires (N t : Nat) (c : CycleCopies d) : Bool :=
  decide (c.countAt N t < c.countAt N (t+1))

theorem countAt_succ (c : CycleCopies d) {N t : Nat} (pos : 0 < N) (bound : c.copies ≤ N) :
    c.countAt N (t+1) = c.countAt N t + (if c.fires N t then 1 else 0) := by
  let u := t*c.copies
  have previous : u/N ≤ (u+c.copies)/N := Nat.div_le_div_right (Nat.le_add_right ..)
  have next : (u+c.copies)/N ≤ u/N+1 := by
    rw [Nat.le_iff_lt_add_one,Nat.div_lt_iff_lt_mul pos]
    have prior : u < (u/N+1)*N := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (u/N))
    simp only [Nat.add_mul,Nat.one_mul] at prior ⊢
    omega
  dsimp only [u] at previous next
  change (t+1)*c.copies/N =
    t*c.copies/N + (if decide (t*c.copies/N < (t+1)*c.copies/N) then 1 else 0)
  simp only [Nat.add_mul,Nat.one_mul,decide_eq_true_eq]
  split <;> omega

end CycleCopies

def sumBy (cs : List (CycleCopies d)) (f : CycleCopies d → Int) : Int := (cs.map f).sum

private theorem sumBy_add (cs : List (CycleCopies d)) (f g : CycleCopies d → Int) :
    sumBy cs (fun c => f c + g c) = sumBy cs f + sumBy cs g := by
  induction cs with
  | nil => simp [sumBy]
  | cons a cs ih =>
    simp only [sumBy,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem sumBy_mul (cs : List (CycleCopies d)) (c : Int) (f : CycleCopies d → Int) :
    sumBy cs (fun a => c*f a) = c*sumBy cs f := by
  induction cs with
  | nil => simp [sumBy]
  | cons a cs ih =>
    simp only [sumBy,List.map_cons,List.sum_cons] at ih ⊢
    rw [Int.mul_add,ih]

private theorem sumBy_le (cs : List (CycleCopies d)) {f g : CycleCopies d → Int}
    (h : ∀ c ∈ cs, f c ≤ g c) : sumBy cs f ≤ sumBy cs g := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons a cs ih =>
    exact Int.add_le_add (h a (by simp)) (ih (fun c hc => h c (by simp [hc])))

def cumulative (N t : Nat) (cs : List (CycleCopies d)) : Effect d :=
  fun j => sumBy cs (fun c => (c.countAt N t : Int)*c.effect j)

def totalEffect (cs : List (CycleCopies d)) : Effect d :=
  fun j => sumBy cs (fun c => (c.copies : Int) * c.effect j)

def effectBudget (cs : List (CycleCopies d)) : Effect d :=
  fun j => sumBy cs (fun c => (c.effect j).natAbs)

private theorem effectBudget_nonneg (cs : List (CycleCopies d)) (j : Fin d) :
    0 ≤ effectBudget cs j := by
  induction cs with
  | nil => exact Int.le_refl _
  | cons a cs ih => exact Int.add_nonneg (Int.natCast_nonneg _) ih

def roundWord (N t : Nat) (cs : List (CycleCopies d)) : List (Effect d) :=
  cs.flatMap fun c => if c.fires N t then c.word else []

private theorem cumulative_zero (N : Nat) (cs : List (CycleCopies d)) :
    cumulative N 0 cs = (fun _ => 0) := by
  funext j
  induction cs with
  | nil => rfl
  | cons c cs ih => simpa [cumulative,sumBy,CycleCopies.countAt] using ih

private theorem cumulative_final {N : Nat} (pos : 0 < N) (cs : List (CycleCopies d)) :
    cumulative N N cs = totalEffect cs := by
  funext j
  simp [cumulative,totalEffect,CycleCopies.countAt,Nat.mul_div_cancel_left _ pos]

private theorem roundWord_effect (N t : Nat) (cs : List (CycleCopies d))
    (positive : 0 < N) (bound : ∀ c ∈ cs, c.copies ≤ N) :
    ∀ j, cumulative N (t+1) cs j =
      cumulative N t cs j + wordEffect (roundWord N t cs) j := by
  intro j
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have step := c.countAt_succ (t := t) positive (bound c (by simp))
    have ht := ih (fun a ha => bound a (by simp [ha]))
    have splitWord : wordEffect (roundWord N t (c::cs)) j =
        (if c.fires N t then c.effect j else 0) + wordEffect (roundWord N t cs) j := by
      simp only [roundWord,List.flatMap_cons,wordEffect_append,addEffect]
      split <;> rfl
    rw [splitWord]
    simp only [cumulative,sumBy,List.map_cons,List.sum_cons] at ht ⊢
    rw [step]
    split <;> (simp [Int.add_mul] at *; omega)

def uniformDeficit (A : Nat) (cs : List (CycleCopies d)) : Prop :=
  ∀ c ∈ cs, ∀ prefixWord rest, c.word = prefixWord ++ rest →
    ∀ j, -(A : Int) ≤ wordEffect prefixWord j

private theorem roundWord_trace (N t : Nat) (cs : List (CycleCopies d)) (A : Nat)
    (safe : uniformDeficit A cs) (x : Effect d)
    (buffer : ∀ j, (A : Int)+effectBudget cs j ≤ x j) :
    Trace x (roundWord N t cs) (addEffect x (wordEffect (roundWord N t cs))) := by
  induction cs generalizing x with
  | nil =>
    have eq : addEffect x (wordEffect (roundWord N t [])) = x := by
      funext j
      simp [addEffect,wordEffect,roundWord]
    rw [eq]
    exact .nil (fun j => by have h := buffer j; simp [effectBudget,sumBy] at h; omega)
  | cons c cs ih =>
    have hd : uniformDeficit A cs := fun a h => safe a (by simp [h])
    have budget (j : Fin d) : effectBudget (c::cs) j =
        (c.effect j).natAbs + effectBudget cs j := by rfl
    by_cases fire : c.fires N t = true
    · have start : Trace x c.word (addEffect x c.effect) := by
        apply Trace.of_prefixSafe
        intro u v uv j
        have hu := safe c (by simp) u v uv j
        have h := buffer j
        have nn := effectBudget_nonneg cs j
        rw [budget] at h
        omega
      have nextBound (j : Fin d) : (A : Int)+effectBudget cs j ≤ addEffect x c.effect j := by
        have h := buffer j
        rw [budget] at h
        have hn := Int.le_natAbs (a := -(c.effect j))
        rw [Int.natAbs_neg] at hn
        unfold addEffect
        omega
      have tr := start.append (ih hd (addEffect x c.effect) nextBound)
      have hw : roundWord N t (c::cs) = c.word ++ roundWord N t cs := by
        simp [roundWord,fire]
      rw [hw,wordEffect_append]
      have eq : addEffect x (addEffect (wordEffect c.word) (wordEffect (roundWord N t cs))) =
          addEffect (addEffect x c.effect) (wordEffect (roundWord N t cs)) := by
        funext j
        simp [addEffect,CycleCopies.effect,Int.add_assoc]
      rw [eq]
      exact tr
    · have hw : roundWord N t (c::cs) = roundWord N t cs := by simp [roundWord,fire]
      rw [hw]
      apply ih hd x
      intro j
      have h := buffer j
      rw [budget] at h
      omega

private theorem interpolation_one (c : CycleCopies d) (N t : Nat) (j : Fin d) (pos : 0 < N) :
    (t : Int)*((c.copies : Int)*c.effect j) -
        (N : Int)*((c.effect j).natAbs : Int) ≤
      (N : Int)*((c.countAt N t : Int)*c.effect j) := by
  let r : Nat := t*c.copies%N
  have hr : r ≤ N := Nat.le_of_lt (Nat.mod_lt _ pos)
  have divEq : N * c.countAt N t + r = t*c.copies := Nat.div_add_mod _ _
  have castEq : (N : Int)*(c.countAt N t : Int) + (r : Int) = (t : Int)*(c.copies : Int) := by
    have eq : ((N * c.countAt N t + r : Nat) : Int) = ((t*c.copies : Nat) : Int) :=
      congrArg Int.ofNat divEq
    simpa only [Int.natCast_add,Int.natCast_mul] using eq
  have err : (r : Int)*c.effect j ≤ (N : Int)*((c.effect j).natAbs : Int) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left Int.le_natAbs (Int.natCast_nonneg r))
      (Int.mul_le_mul_of_nonneg_right (by omega) (Int.natCast_nonneg _))
  have eq := congrArg (fun a : Int => a * c.effect j) castEq
  simp only [Int.add_mul,Int.mul_assoc] at eq
  omega

private theorem interpolation_sum (cs : List (CycleCopies d)) (N t : Nat) (j : Fin d)
    (pos : 0 < N) :
    (t : Int)*totalEffect cs j - (N : Int)*effectBudget cs j ≤ (N : Int)*cumulative N t cs j := by
  have h := sumBy_le cs (fun c _ => interpolation_one c N t j pos)
  have sub (a b : CycleCopies d → Int) :
      sumBy cs (fun c => a c-b c) = sumBy cs a-sumBy cs b := by
    have := sumBy_add cs a (fun c => (-1)*b c)
    rw [sumBy_mul] at this
    simpa [Int.sub_eq_add_neg] using this
  rw [sub,sumBy_mul,sumBy_mul,sumBy_mul] at h
  exact h

private theorem uniform_round_buffer (cs : List (CycleCopies d)) (A : Nat)
    {N t : Nat} (pos : 0 < N) (time : t ≤ N) (x y : Effect d)
    (target : y = addEffect x (totalEffect cs))
    (hx : ∀ j, (A : Int)+2*effectBudget cs j ≤ x j)
    (hy : ∀ j, (A : Int)+2*effectBudget cs j ≤ y j) :
    ∀ j, (A : Int)+effectBudget cs j ≤ addEffect x (cumulative N t cs) j := by
  intro j
  let B : Int := (A : Int)+2*effectBudget cs j
  have start : B ≤ x j := hx j
  have finish : B ≤ y j := hy j
  have tpos : (0 : Int) ≤ (t : Int) := Int.natCast_nonneg _
  have rem : (0 : Int) ≤ (N : Int)-(t : Int) := by omega
  have convex := Int.add_le_add (Int.mul_le_mul_of_nonneg_right start rem)
    (Int.mul_le_mul_of_nonneg_right finish tpos)
  have convex' : (N : Int)*B ≤ (N : Int)*x j + (t : Int)*totalEffect cs j := by
    have atEnd : y j = x j + totalEffect cs j := congrFun target j
    rw [atEnd] at convex
    simp only [Int.mul_sub,Int.add_mul] at convex
    rw [Int.mul_comm B N, Int.mul_comm (x j) N, Int.mul_comm (totalEffect cs j) t] at convex
    omega
  have interp := interpolation_sum cs N t j pos
  have goal := calc
    (N : Int)*((A : Int)+effectBudget cs j)
        = (N : Int)*B - (N : Int)*effectBudget cs j := by
          dsimp [B]
          simp only [Int.mul_add,← Int.mul_assoc]
          have two : (N : Int)*2 = (N : Int)+(N : Int) := by omega
          rw [two,Int.add_mul]
          omega
    _ ≤ (N : Int)*x j + (N : Int)*cumulative N t cs j := by omega
    _ = (N : Int)*(addEffect x (cumulative N t cs) j) := by rw [addEffect, Int.mul_add]
  exact Int.le_of_mul_le_mul_left goal (by omega : (0 : Int) < (N : Int))

def balancedWord (N : Nat) (cs : List (CycleCopies d)) : Nat → List (Effect d)
  | 0 => []
  | t+1 => balancedWord N cs t ++ roundWord N t cs

private theorem balancedWord_trace (cs : List (CycleCopies d)) (A : Nat)
    {N : Nat} (positive : 0 < N) (cap : ∀ c ∈ cs, c.copies ≤ N)
    (safe : uniformDeficit A cs) (x y : Effect d)
    (target : y = addEffect x (totalEffect cs))
    (hx : ∀ j, (A : Int)+2*effectBudget cs j ≤ x j)
    (hy : ∀ j, (A : Int)+2*effectBudget cs j ≤ y j) (t : Nat) (bound : t ≤ N) :
    Trace x (balancedWord N cs t) (addEffect x (cumulative N t cs)) := by
  induction t with
  | zero =>
    have eq : addEffect x (cumulative N 0 cs) = x := by
      rw [cumulative_zero]
      funext j
      simp [addEffect]
    rw [eq]
    exact .nil (fun j => by have h := hx j; have := effectBudget_nonneg cs j; omega)
  | succ t ih =>
    have le : t ≤ N := Nat.le_of_succ_le bound
    have tr := roundWord_trace N t cs A safe _ (uniform_round_buffer cs A positive le x y target hx hy)
    have eq : addEffect (addEffect x (cumulative N t cs)) (wordEffect (roundWord N t cs)) =
        addEffect x (cumulative N (t+1) cs) := by
      funext j
      have sumEq := roundWord_effect N t cs positive cap j
      simp only [addEffect]
      omega
    rw [← eq]
    exact (ih le).append tr

/-- The bounded-buffer execution of the prescribed copies in Lemma 4.1.
    The buffer formula is independent of the multiplicities. -/
theorem trace_balanced_cycles (cs : List (CycleCopies d)) (A : Nat) (x y : Effect d)
    (safe : uniformDeficit A cs) (target : y = addEffect x (totalEffect cs))
    (hx : ∀ j, (A : Int)+2*effectBudget cs j ≤ x j)
    (hy : ∀ j, (A : Int)+2*effectBudget cs j ≤ y j) :
    let N := (cs.map CycleCopies.copies).sum + 1
    Trace x (balancedWord N cs N) y := by
  intro N
  have positive : 0 < N := Nat.zero_lt_succ _
  have cap : ∀ c ∈ cs, c.copies ≤ N := by
    intro c hc
    have mem : c.copies ∈ cs.map CycleCopies.copies := List.mem_map.mpr ⟨c,hc,rfl⟩
    have le_sum (xs : List Nat) {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
      induction xs with
      | nil => cases h
      | cons b bs ih =>
        simp only [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h
          omega
    have le := le_sum _ mem
    exact Nat.le_trans le (Nat.le_add_right ..)
  have tr := balancedWord_trace cs A positive cap safe x y target hx hy N (Nat.le_refl _)
  rwa [cumulative_final positive, ← target] at tr

end AckermannBVASS
