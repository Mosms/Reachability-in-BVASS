import BoundedOne.Algorithm.Pebble

/-! Space accounting for the midpoint search. The edge oracle has a separate
scratch-space budget. The second component of measured reports peak space
of the underlying search rather than space of the instrumentation. -/

namespace BoundedOne.SearchSpace
open Pebble

private def scan (p : Nat → Bool × Nat) : Nat → Bool × Nat
  | 0 => (false,0)
  | n+1 =>
    let test := p n
    if test.1 then test
    else
      let remaining := scan p n
      (remaining.1,max test.2 remaining.2)

private theorem scan_correct (p : Nat → Bool × Nat) (n : Nat) :
    (scan p n).1 = anyBelow (fun i => (p i).1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases ht : (p n).1 = true <;> simp [scan,anyBelow,ht,ih]

private theorem scan_bound (p : Nat → Bool × Nat) (n budget : Nat)
    (h : ∀ i < n, (p i).2 ≤ budget) : (scan p n).2 ≤ budget := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have curr := h n (by omega)
    have past := ih (fun i hi => h i (by omega))
    by_cases ht : (p n).1 = true
    · simpa only [scan,ite_eq_left ht] using curr
    · simp only [scan,ite_eq_right ht]
      exact Nat.max_le.mpr ⟨curr,past⟩

def measured {N : Nat} (edge : Fin N → Fin N → Bool) (frame scratch : Nat) :
    Nat → Fin N → Fin N → Bool × Nat
  | 0,a,b => (a == b || edge a b, frame+scratch)
  | d+1,a,b =>
    let result := scan (fun i =>
      if h : i < N then
        let first := measured edge frame scratch d a ⟨i,h⟩
        if first.1 then
          let second := measured edge frame scratch d ⟨i,h⟩ b
          (second.1,max first.2 second.2)
        else first
      else (false,0)) N
    (result.1,frame+result.2)

theorem measured_exact {N frame scratch} (e : Fin N → Fin N → Bool) (d : Nat) (a b : Fin N) :
    (measured e frame scratch d a b).1 = midpoint e d a b := by
  induction d generalizing a b with
  | zero => rfl
  | succ d ih =>
    simp only [measured, scan_correct, midpoint]
    congr 1
    funext i
    by_cases h : i < N
    · simp only [dite_eq_left h]
      by_cases first : midpoint e d a ⟨i,h⟩ = true <;> simp [ih,first]
    · simp [h]

theorem measured_bound {N frame scratch} (e : Fin N → Fin N → Bool) (d : Nat) (a b : Fin N) :
    (measured e frame scratch d a b).2 ≤ (d+1)*frame+scratch := by
  induction d generalizing a b with
  | zero => simp [measured]
  | succ d ih =>
    rw [measured]
    have limit : (scan (fun i =>
      if h : i < N then
        let first := measured e frame scratch d a ⟨i,h⟩
        if first.1 then
          let second := measured e frame scratch d ⟨i,h⟩ b
          (second.1,max first.2 second.2)
        else first
      else (false,0)) N).2 ≤ (d+1)*frame+scratch := by
      apply scan_bound
      intro i h
      simp only [dite_eq_left h]
      split
      · exact Nat.max_le.mpr ⟨ih _ _,ih _ _⟩
      · exact ih _ _
    simpa only [Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      Nat.add_le_add_left limit frame

def wordBits (n k : Nat) := k*((n+1).log2+1)+1

theorem board_bound (n k : Nat) : boardCount n k + 1 ≤ 2^wordBits n k := by
  have base : n+1 ≤ 2^((n+1).log2+1) :=
    Nat.le_of_lt ((Nat.log2_lt (by omega : n+1 ≠ 0)).mp (by omega))
  have bound := Nat.pow_le_pow_left base k
  rw [← Nat.pow_mul, Nat.mul_comm ((n+1).log2+1) k] at bound
  have positive : 0 < (2:Nat)^(k*((n+1).log2+1)) := Nat.pow_pos (by decide)
  unfold wordBits boardCount
  rw [Nat.pow_succ]
  omega

theorem depth_bound (n k : Nat) : (boardCount n k).log2+1 ≤ wordBits n k := by
  have count := board_bound n k
  have positive : 0 < boardCount n k := Nat.pow_pos (by omega : 0 < n+1)
  exact (Nat.log2_lt (by omega : boardCount n k ≠ 0)).mpr (by omega)

/-- A frame allocates fields for its endpoints, midpoint counter, depth and
control flags. All its integer fields use at most one more bit than a vertex. -/
def frameBits (n k : Nat) := 6*(wordBits n k+1)

theorem registerSearchSpace (g : Rules) (n k target scratch : Nat)
    (a b : Fin (boardCount n k + 1)) :
    (measured (boardEdge g n k target) (frameBits n k) scratch
      ((boardCount n k).log2+1) a b).2 ≤ 6*(wordBits n k+1)^2+scratch := by
  have h := measured_bound (boardEdge g n k target) (frame := frameBits n k)
    (scratch := scratch) ((boardCount n k).log2+1) a b
  apply Nat.le_trans h
  apply Nat.add_le_add_right
  have d := depth_bound n k
  have mul := Nat.mul_le_mul_right (frameBits n k)
    (show (boardCount n k).log2+1+1 ≤ wordBits n k+1 by omega)
  simpa [frameBits,Nat.pow_two,Nat.mul_left_comm] using mul

end BoundedOne.SearchSpace
