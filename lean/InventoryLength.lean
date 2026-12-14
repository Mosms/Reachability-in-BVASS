import ShortCodes
namespace AckermannBVASS.Short
open Joint.PlaneRank

def Run (E : Q → Q → Effect d → Prop) (p q : Q) (x y : Vec d) (n : Nat) :=
  ∃ w : List (Effect d), w.length ≤ n ∧ EffectWalk E p q w ∧ Trace (intVec x) w (intVec y)

def lengthSum (cs : List (CycleCopies d)) := (cs.map fun c => c.word.length).sum

theorem balanced_length (cs : List (CycleCopies d)) (N t : Nat) :
    (balancedWord N cs t).length ≤ t * lengthSum cs := by
  induction t with
  | zero => simp [balancedWord]
  | succ t ih =>
    rw [balancedWord,List.length_append,Nat.succ_mul]
    apply Nat.add_le_add ih
    clear ih
    induction cs with
    | nil => exact Nat.le_refl _
    | cons c cs ih =>
      simp only [roundWord,List.flatMap_cons,List.length_append,lengthSum,List.map_cons,List.sum_cons] at *
      apply Nat.add_le_add _ ih
      split <;> simp

def charge (kinds : List α) (body : α → List (Effect d)) (n : Nat) :=
  (kinds.length*n+1)*(kinds.map fun a => (body a).length).sum

theorem inventory_run {E : Q → Q → Effect d → Prop} [DecidableEq α]
    (kinds requested : List α) (body : α → List (Effect d)) (A : Nat)
    (x y : Vec d) (unique : kinds.Nodup) (members : ∀ a ∈ requested, a ∈ kinds)
    (all : ∀ a ∈ kinds, EffectWalk E o o (body a))
    (safe : ∀ a ∈ kinds, ∀ p s, body a = p++s → ∀ j, -(A : Int) ≤ wordEffect p j)
    (target : intVec y = addEffect (intVec x) (wordEffect (requested.flatMap body)))
    (hx : ∀ j, (A : Int)+2*((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum)
      ≤ (x j : Int))
    (hy : ∀ j, (A : Int)+2*((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum)
      ≤ (y j : Int)) : Run E o o x y (charge kinds body requested.length) := by
  let cs := inventory kinds requested body
  let N := (cs.map CycleCopies.copies).sum+1
  refine ⟨balancedWord N cs N,?_,EffectWalk.balancedWord_closed N N cs ?_,
    trace_balanced_cycles cs A (intVec x) (intVec y) ?_ ?_ ?_ ?_⟩
  · have h : N ≤ kinds.length * requested.length + 1 := by
      apply Nat.succ_le_succ
      have m := sum_map cs CycleCopies.copies (n := requested.length) (by
        intro c g
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp g
        exact List.count_le_length)
      simpa [cs,inventory] using m
    apply Nat.le_trans (balanced_length ..)
    unfold charge
    apply Nat.mul_le_mul h
    simp [lengthSum,cs,inventory,Function.comp_def]
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact all a ha
  · intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact safe a ha
  · unfold cs; rw [inventory_effect kinds requested body unique members]
    exact target
  · intro j
    rw [inventory_budget]
    exact hx j
  · intro j
    rw [inventory_budget]
    exact hy j

private theorem le_sum_of_mem_nat (xs : List Nat) {a : Nat} (h : a ∈ xs) : a ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons b bs ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h
      omega
theorem uniform_run {E : Q → Q → Effect d → Prop} [DecidableEq α]
    (kinds requested : List α) (body : α → List (Effect d))
    (x y : Vec d) (unique : kinds.Nodup) (members : ∀ a ∈ requested, a ∈ kinds)
    (all : ∀ a ∈ kinds, EffectWalk E o o (body a))
    (target : intVec y = addEffect (intVec x) (wordEffect (requested.flatMap body)))
    (hx : ∀ j, 3*inventoryMagnitude kinds body ≤ x j)
    (hy : ∀ j, 3*inventoryMagnitude kinds body ≤ y j) : Run E o o x y (charge kinds body requested.length) := by
  have bound (j : Fin d) : ((kinds.map fun a => ((wordEffect (body a) j).natAbs : Int)).sum) ≤
      (inventoryMagnitude kinds body : Int) := by
    clear members all hx hy
    induction kinds with
    | nil => exact Int.le_refl _
    | cons a ks ih =>
      have tail := ih (List.nodup_cons.mp unique).2
      have first := wordEffect_abs_le (body a) j
      simp only [List.map_cons,List.sum_cons,inventoryMagnitude,Int.natCast_add] at tail ⊢
      exact Int.add_le_add (by omega) tail
  apply inventory_run kinds requested body (inventoryMagnitude kinds body) x y unique members all
  · intro a ha p s eq j
    have sum := le_sum_of_mem_nat (kinds.map fun b => wordMagnitude (body b))
      (List.mem_map.mpr ⟨a,ha,rfl⟩)
    change wordMagnitude (body a) ≤ inventoryMagnitude kinds body at sum
    rw [eq,wordMagnitude_append] at sum
    have abs := wordEffect_abs_le p j
    have neg := Int.le_natAbs (a := -(wordEffect p j))
    rw [Int.natAbs_neg] at neg
    omega
  · exact target
  · intro j
    have h := hx j
    have := bound j
    omega
  · intro j
    have h := hy j
    have := bound j
    omega


end AckermannBVASS.Short
