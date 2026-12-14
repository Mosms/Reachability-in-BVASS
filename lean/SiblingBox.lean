import NegCycles

namespace AckermannBVASS.Siblings
open Rows Trees

def largeOn (B : Nat) (v z : Vec n) := ∀ j, 0 < v j → B < z j

theorem periods_bound (B : Nat) (P : List (Vec n)) (c : Fin P.length → Nat) :
    (∀ j, monoidSum P c j ≤ B * (P.map norm).sum) ∨
    ∃ v ∈ P, v ≠ zero n ∧ largeOn B v (monoidSum P c) := by
  induction P with
  | nil =>
    left; intro j; simp [monoidSum]
  | cons p P ih =>
    rw [monoidSum_cons]
    rcases ih (fun i => c i.succ) with small | ⟨v,mem,nz,big⟩
    · by_cases h : B < c 0 ∧ p ≠ zero n
      · refine .inr ⟨p,List.mem_cons_self,h.2,?_⟩
        intro j pos
        exact Nat.lt_of_lt_of_le h.1 (Nat.le_trans
          (by simpa using Nat.mul_le_mul_left (c 0) pos : c 0 ≤ c 0 * p j)
          (Nat.le_add_right ..))
      left
      intro j
      have le : c 0 * p j ≤ B * norm p := by
        by_cases e : p = zero n
        · simp [e,zero]
        · exact Nat.mul_le_mul (Nat.le_of_not_lt (fun l => h ⟨l,e⟩)) (norm_covers p j)
      rw [List.map_cons,List.sum_cons,Nat.mul_add]
      exact Nat.add_le_add le (small j)
    · exact .inr ⟨v,List.mem_cons_of_mem _ mem,nz,fun j pos =>
        Nat.lt_of_lt_of_le (big j pos) (Nat.le_add_left ..)⟩

def radius (B : Nat) (S : LinearPresentation n) :=
  (S.map fun c => norm c.1 + B * (c.2.map norm).sum).sum

theorem period_of_outside (S : LinearPresentation n) (h : S.holds z)
    (out : ¬ ∀ j, z j ≤ radius B S) :
    ∃ c ∈ S, ∃ v ∈ c.2, v ≠ zero n ∧ largeOn B v z := by
  obtain ⟨c,hc,k,rfl⟩ := h
  rcases periods_bound B c.2 k with small | ⟨v,mem,nz,big⟩
  · exact False.elim (out fun j => Nat.le_trans (Nat.add_le_add (norm_covers c.1 j) (small j))
      (summand (List.mem_map.mpr ⟨c,hc,rfl⟩)))
  · exact ⟨c,hc,v,mem,nz,fun j pos => Nat.lt_of_lt_of_le (big j pos) (Nat.le_add_left ..)⟩

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (B : Nat) (S : LinearPresentation n) (E : Sets D d q) (M : List (Mark q n))

structure Smaller : Prop where
  cover : ∀ p x, Reach (system T) p x → S.holds (project sel x)
  bounded : ∀ u ∈ M, ∀ j, u.2 j ≤ B
  stored : ∀ c ∈ S, ∀ v ∈ c.2, v ≠ zero n → ∀ p x, Reach (system T) p x →
    ∃ y, (p,y) ∈ M ∧ ∀ j, v j = 0 → y j ≤ x (sel j)
  paths : ∀ c ∈ S, ∀ v ∈ c.2, v ≠ zero n → ∀ p x, Reach (system T) p x →
    ¬ (E p).atVec x → largeOn B v (project sel x) → success solve sel T M b p (project sel x) = true

variable {solve sel T b B S E M}

theorem sibling_box (s : Smaller solve sel T b B S E M) (h : Reach (system T) p x)
    (out : ¬ inside sel (radius B S) x) :
    (∃ y, (p,y) ∈ M ∧ dominates (project sel x) y ∧ y ≠ project sel x) ∧
    (Fails solve sel T M b p x → (E p).atVec x) := by
  obtain ⟨c,hc,v,hv,nz,big⟩ := period_of_outside S (s.cover p x h) out
  obtain ⟨y,hy,le⟩ := s.stored c hc v hv nz p x h
  refine ⟨⟨y,hy,?_,?_⟩,?_⟩
  · intro j
    by_cases e : v j = 0
    · exact le j e
    · exact Nat.le_trans (s.bounded _ hy j) (Nat.le_of_lt (big j (by omega)))
  · rintro rfl
    apply nz
    funext j
    exact Nat.eq_zero_of_not_pos (fun pos => Nat.not_lt_of_le (s.bounded _ hy j) (big j pos))
  · intro fail
    by_cases e : (E p).atVec x
    · exact e
    exact Bool.noConfusion ((s.paths c hc v hv nz p x h e big).symm.trans fail)

end AckermannBVASS.Siblings
