import AckermannBVASS.Demands

namespace AckermannBVASS

private theorem least_nat {P : Nat → Prop} (n : Nat) (h : P n) :
    ∃ z, P z ∧ ∀ m, P m → z ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases smaller : ∃ m < n, P m
    · obtain ⟨m,hm,hP⟩ := smaller
      exact ih m hm hP
    · exact ⟨n,h,fun m hm => Nat.le_of_not_gt (fun lt => smaller ⟨m,lt,hm⟩)⟩

/-- Choose a minimum of a nonempty tail. No bound on its position is claimed. -/
private theorem exists_tail_minimiser (f : Nat → Nat) (b : Nat) :
    ∃ n ≥ b, ∀ m ≥ b, f n ≤ f m := by
  obtain ⟨v,⟨n,hn,hv⟩, least⟩ := least_nat (P := fun z => ∃ n ≥ b, f n = z)
    (f b) ⟨b,Nat.le_refl _,rfl⟩
  refine ⟨n,hn,fun m hm => ?_⟩
  rw [hv]
  exact least (f m) ⟨m,hm,rfl⟩

noncomputable def tailMinimiser (f : Nat → Nat) (b : Nat) : Nat :=
  Classical.choose (exists_tail_minimiser f b)

private theorem tailMinimiser_ge (f : Nat → Nat) (b : Nat) :
    b ≤ tailMinimiser f b := (Classical.choose_spec (exists_tail_minimiser f b)).1

private theorem tailMinimiser_min (f : Nat → Nat) {m b : Nat} (hm : b ≤ m) :
    f (tailMinimiser f b) ≤ f m := (Classical.choose_spec (exists_tail_minimiser f b)).2 m hm

noncomputable def minSubsequence (f : Nat → Nat) : Nat → Nat
  | 0 => tailMinimiser f 0
  | n+1 => tailMinimiser f (minSubsequence f n+1)

theorem minSubsequence_strict (f : Nat → Nat) {i j : Nat} (h : i < j) :
    minSubsequence f i < minSubsequence f j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have he := tailMinimiser_ge f (minSubsequence f j+1)
    change minSubsequence f j+1 ≤ minSubsequence f (j+1) at he
    by_cases hj : i = j
    · subst i
      omega
    · have old := ih (by omega)
      omega

theorem minSubsequence_monotone (f : Nat → Nat) {i j : Nat} (h : i ≤ j) :
    f (minSubsequence f i) ≤ f (minSubsequence f j) := by
  by_cases eq : i = j
  · subst j
    exact Nat.le_refl _
  · have hs := minSubsequence_strict f (show i < j by omega)
    cases i with
    | zero => exact tailMinimiser_min f (Nat.zero_le _)
    | succ i =>
      have prev := minSubsequence_strict f (show i < i+1 by omega)
      exact tailMinimiser_min f (show minSubsequence f i+1 ≤ minSubsequence f j by omega)

/-- Qualitative Dickson lemma in an arbitrary finite dimension. -/
theorem dickson (f : Nat → Vec d) :
    ∃ i j, i < j ∧ dominates (f j) (f i) := by
  induction d with
  | zero =>
    refine ⟨0,1,by decide,fun j => ?_⟩
    exact Fin.elim0 j
  | succ d ih =>
    let value : Nat → Nat := fun i => f i 0
    let s := minSubsequence value
    obtain ⟨i,j,hi,hd⟩ := ih (fun k c => f (s k) c.succ)
    refine ⟨s i,s j,minSubsequence_strict value hi,?_⟩
    intro c
    refine Fin.cases ?_ (fun j => ?_) c
    · exact minSubsequence_monotone value (Nat.le_of_lt hi)
    · exact hd j

/-- Add two coordinates (colour and its complement) to force a comparison
    to occur within a single colour. -/
theorem coloured_dickson (colour : Nat → Fin k) (f : Nat → Vec d) :
    ∃ i j, i < j ∧ colour i = colour j ∧ dominates (f j) (f i) := by
  let embed : Nat → Vec (d+2) := fun i =>
    Fin.cases (colour i).val (Fin.cases (k-(colour i).val) (f i))
  obtain ⟨i,j,hij,h⟩ := dickson embed
  have h₁ : (colour i).val ≤ (colour j).val := h 0
  have h₂ : k-(colour i).val ≤ k-(colour j).val := h (Fin.succ 0)
  refine ⟨i,j,hij,Fin.ext (by have := (colour j).isLt; omega),fun c => ?_⟩
  exact h c.succ.succ

end AckermannBVASS
