import Reverse

namespace AckermannBVASS.Siblings
open Rows Rank

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d)
    (T : Table D d q) (b : Vec n)

def active (M : List (Mark q n)) (z : Mark q n) :=
  !basisCoversB M z && success solve sel T M b z.1 z.2

def loop : Nat → List (Mark q n) → List (Mark q n) → List (Mark q n)
  | 0,_,M => M
  | k+1,L,M =>
    let A := L.filter (active solve sel T b M)
    if A.isEmpty then M
    else loop k (L.filter (fun z => !active solve sel T b M z)) (A++M)

def Real (M : List (Mark q n)) :=
  ∀ z ∈ M, ∃ x, Reach (system T) z.1 x ∧ project sel x = z.2

def Stable (L M : List (Mark q n)) :=
  ∀ z ∈ L, success solve sel T M b z.1 z.2 = true → BasisCovers M z

def Lifts (L : List (Mark q n)) :=
  ∀ M, Real sel T M → ∀ z ∈ L, active solve sel T b M z = true →
    ∃ x, Reach (system T) z.1 x ∧ project sel x = z.2

theorem split_length (L : List α) (P : α → Bool) :
    (L.filter P).length + (L.filter (fun z => !P z)).length = L.length := by
  induction L with
  | nil => rfl
  | cons z L ih => cases h : P z <;> simp [h] <;> omega

theorem loop_spec (L M : List (Mark q n)) (k : Nat) (len : L.length ≤ k)
    (lift : Lifts solve sel T b L) (real : Real sel T M) :
    let F := loop solve sel T b k L M
    M ⊆ F ∧ Real sel T F ∧ F.length ≤ L.length + M.length ∧ Stable solve sel T b L F := by
  induction k generalizing L M with
  | zero =>
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
    subst L
    simp [loop,real,Stable]
  | succ k ih =>
    let P := active solve sel T b M
    let A := L.filter P
    let B := L.filter (fun z => !P z)
    have sum : A.length + B.length = L.length := split_length L P
    rw [loop]
    dsimp only
    split
    · rename_i empty
      have nil : A = [] := List.isEmpty_iff.mp empty
      refine ⟨List.Subset.refl _,real,by omega,?_⟩
      intro z mem hit
      apply (basisCoversB_correct ..).mp
      by_cases h : basisCoversB M z = true
      · exact h
      have bad : z ∈ A := List.mem_filter.mpr ⟨mem,by simp [P,active,h,hit]⟩
      simp [nil] at bad
    · rename_i ne
      have nonempty : A.length ≠ 0 := fun h => ne (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp h))
      have sub : B ⊆ L := fun _ h => (List.mem_filter.mp h).1
      have ok : Real sel T (A++M) := by
        intro z hz
        rcases List.mem_append.mp hz with m | m
        · exact lift M real z (List.mem_filter.mp m).1 (List.mem_filter.mp m).2
        · exact real z m
      obtain ⟨ext,sound,bound,stable⟩ := ih B (A++M) (by omega)
        (fun N r z h => lift N r z (sub h)) ok
      refine ⟨fun _ h => ext (List.mem_append_right _ h),sound,?_,?_⟩
      · apply Nat.le_trans bound
        rw [List.length_append]
        omega
      · intro z hz hit
        cases h : P z with
        | true => exact ⟨z,ext (List.mem_append_left _ (List.mem_filter.mpr ⟨hz,h⟩)),rfl,
            fun _ => Nat.le_refl _⟩
        | false => exact stable z (List.mem_filter.mpr ⟨hz,by simp [h]⟩) hit

def box (q n H : Nat) : List (Mark q n) :=
  (List.finRange q).flatMap fun p => (boxVectors H n).map (Prod.mk p)

theorem box_mem (z : Mark q n) : z ∈ box q n H ↔ ∀ j, z.2 j ≤ H := by
  rcases z with ⟨p,x⟩
  simp [box,boxVectors_correct]

theorem flat_size (L : List α) (f : α → List β) (h : ∀ a, (f a).length = m) :
    (L.flatMap f).length = L.length*m := by
  induction L <;> simp_all [Nat.succ_mul,Nat.add_comm]

theorem box_size (q n H : Nat) : (box q n H).length = q*(H+1)^n := by
  have aux (k : Nat) : (boxVectors H k).length = (H+1)^k := by
    induction k with
    | zero => simp [boxVectors]
    | succ k ih =>
      rw [boxVectors,flat_size _ _ (m := (H+1)^k) (by simp [ih])]
      simp [Nat.pow_succ,Nat.mul_comm]
  rw [box,flat_size _ _ (m := (H+1)^n) (by simp [aux]),List.length_finRange]

end AckermannBVASS.Siblings
