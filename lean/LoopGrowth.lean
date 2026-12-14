import GraphMass
import SpineHeight
import SingletonLeaves
namespace AckermannBVASS.Siblings
open Rows
variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n}
  {solve : Unary.Solver D d} {L M : List (Mark q n)}

def BoundedLifts (sel : Fin n → Fin d) (T : Table D d q) (M : List (Mark q n)) (s : Nat) :=
  ∀ z ∈ M, ∃ x, Height.small (system T) s z.1 x ∧ norm x ≤ s ∧ project sel x = z.2

theorem BoundedLifts.up (h : BoundedLifts sel T M s) (l : s ≤ t) :
    BoundedLifts sel T M t := by
  intro z m
  obtain ⟨x,run,u,e⟩ := h z m
  exact ⟨x,Inventory.small_up run l,Nat.le_trans u l,e⟩

theorem cache_bounded (T : Table D d q) {C : List (Mark q d)}
    (l : 1 ≤ s) (h : ∀ u ∈ C, norm u.2 ≤ s) :
    BoundedLifts sel (withLeaves T C) (restrictList sel C) s := by
  intro z m
  obtain ⟨u,t,rfl⟩ := List.mem_map.mp m
  exact ⟨_,Inventory.small_up (cached_leaf T t) l,h _ t,rfl⟩

def AffineStep (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T U : Table D d q)
    (b : Vec n) (L : List (Mark q n)) (a B s₀ : Nat) :=
  ∀ (M : List (Mark q n)) (s : Nat), mass solve sel T M ≤ B → s₀ ≤ s → BoundedLifts sel U M s →
    ∀ z ∈ L, active solve sel T b M z = true →
      ∃ x, Height.small (system U) (a*(s+1)) z.1 x ∧ norm x ≤ a*(s+1) ∧ project sel x = z.2

theorem loop_bounded {U : Table D d q} (step : AffineStep solve sel T U b L a B s₀)
    (lim : mass solve sel T (L++M) ≤ B) (low : s₀ ≤ s)
    (h : BoundedLifts sel U M s) (k : Nat) :
    BoundedLifts sel U (loop solve sel T b k L M) ((a+1)^k*(s+1)-1) := by
  induction k generalizing s L M with
  | zero => simpa [loop] using h
  | succ k ih =>
    let P := active solve sel T b M
    have l : s ≤ (a+1)*(s+1)-1 := by rw [Nat.succ_mul]; omega
    have mlim : mass solve sel T M ≤ B := by rw [mass_append] at lim; omega
    rw [loop]
    split
    · apply h.up
      have g := Nat.le_mul_of_pos_left ((a+1)*(s+1)) (Nat.pow_pos (n := k) (Nat.succ_pos a))
      rw [Nat.pow_succ,Nat.mul_assoc]; exact Nat.le_trans l (Nat.sub_le_sub_right g _)
    have w : BoundedLifts sel U (L.filter P ++ M) ((a+1)*(s+1)-1) := by
      intro z m
      rcases List.mem_append.mp m with t | t
      · obtain ⟨x,r,g,e⟩ := step _ _ mlim low h _ (List.mem_filter.mp t).1 (List.mem_filter.mp t).2
        have v : a*(s+1) ≤ (a+1)*(s+1)-1 := by rw [Nat.succ_mul]; omega
        exact ⟨x,Inventory.small_up r v,Nat.le_trans g v,e⟩
      exact h.up l z t
    have small : AffineStep solve sel T U b (L.filter fun z => !P z) a B s₀ :=
      fun _ _ u v g _ m => step _ _ u v g _ (List.mem_filter.mp m).1
    apply (ih small (by rw [mass_partition]; exact lim) (Nat.le_trans low l) w).up
    rw [Nat.pow_succ,Nat.mul_assoc,Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))]
    exact Nat.le_refl _
end AckermannBVASS.Siblings
