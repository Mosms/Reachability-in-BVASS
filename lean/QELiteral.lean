import QEDepth
import DNF
namespace AckermannBVASS.QE

theorem complement_length {a : LinearAtom n} (h : Fits B B a) :
    a.complement.length ≤ B+2 := by
  have m := h.1
  unfold LinearAtom.complement
  cases e : a.kind with
  | weak | equal => simp
  | congruence k =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [modulus,e] at m
      rw [List.length_map]
      apply Nat.le_trans (List.length_filter_le ..)
      rw [List.length_range]
      omega

theorem complement_fit {a : LinearAtom n} (h : Fits B B a) (m : b ∈ a.complement) :
    Fits B (B+B+1) b := by
  have l := Nat.le_trans (mod_pos _) h.1
  have u := h.2.2
  have left : Fits B (B+B+1) a.leNeg := by
    refine ⟨l,fun j => ?_,?_⟩
    · simpa [LinearAtom.leNeg,AffineTerm.add,AffineTerm.const,AffineTerm.scale] using h.2.1 j
    · simp [LinearAtom.leNeg,AffineTerm.add,AffineTerm.const,AffineTerm.scale]; omega
  have right : Fits B (B+B+1) a.ltZero := by
    refine ⟨l,fun j => ?_,?_⟩
    · simpa [LinearAtom.ltZero,AffineTerm.add,AffineTerm.const] using h.2.1 j
    · simp [LinearAtom.ltZero,AffineTerm.add,AffineTerm.const]; omega
  unfold LinearAtom.complement at m
  split at m
  · simp at m; subst b; exact left
  · simp at m; rcases m with rfl|rfl <;> assumption
  · simp at m; rcases m with rfl|rfl <;> assumption
  · rename_i k e
    obtain ⟨r,g,rfl⟩ := List.mem_map.mp m
    refine ⟨h.1,fun j => ?_,?_⟩
    · simpa [LinearAtom.shift,AffineTerm.add,AffineTerm.const] using h.2.1 j
    · have l := List.mem_range.mp (List.mem_filter.mp g).1
      have v := h.1
      simp only [modulus,e] at v
      simp [LinearAtom.shift,AffineTerm.add,AffineTerm.const]
      omega

def Compact (B L : Nat) (D : Disjunction n) :=
  D.length ≤ (B+2)^L ∧ ∀ C ∈ D, C.length ≤ L ∧ ∀ a ∈ C, Fits B (B+B+1) a

theorem literal (sign : Bool) {a : LinearAtom n} (h : Fits B B a) :
    Compact B 1 (QuantifierFree.disjuncts sign (.atom a)) := by
  cases sign with
  | false =>
    simp only [QuantifierFree.disjuncts,Bool.false_eq_true,↓reduceIte]
    refine ⟨by simpa using complement_length h,?_⟩
    intro C m
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.le_refl _,by simpa using complement_fit h g⟩
  | true =>
    simp only [QuantifierFree.disjuncts,↓reduceIte]
    refine ⟨by simp,?_⟩
    intro C m
    simp at m; subst C
    exact ⟨Nat.le_refl _,by simpa using (show Fits B (B+B+1) a from
      ⟨h.1,h.2.1,Nat.le_trans h.2.2 (by omega)⟩)⟩
end AckermannBVASS.QE
