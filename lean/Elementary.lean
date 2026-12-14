import BoxCost
namespace LinearBVASS
open AckermannBVASS
variable {α : Type} {s f g : α → Nat}

def Elementary (s f : α → Nat) := ∃ k, ∀ x, f x ≤ budget 2 k (s x)

theorem initial (h : ∀ x, f x ≤ s x) : Elementary s f := ⟨0,h⟩

theorem fixed (k : Nat) : Elementary s (fun _ => k) :=
  ⟨k,fun x => Nat.le_trans (Nat.le_add_left ..) (iterate_ge_add _ (F_ge_succ 2) k (s x))⟩

theorem Elementary.smaller (h : Elementary s f) (l : ∀ x, g x ≤ f x) : Elementary s g := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun x => Nat.le_trans (l x) (hk x)⟩

theorem Elementary.pair (a : Elementary s f) (b : Elementary s g)
    (op : Nat → Nat → Nat) (cost : ∀ u x y, x ≤ u → y ≤ u → op x y ≤ budget 2 c u) :
    Elementary s (fun z => op (f z) (g z)) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨max i j + c,fun z => ?_⟩
  unfold budget
  rw [iterate_add]
  exact cost _ _ _ (Nat.le_trans (hi z) (mono (Nat.le_refl 2) (Nat.le_max_left ..) (Nat.le_refl _)))
    (Nat.le_trans (hj z) (mono (Nat.le_refl 2) (Nat.le_max_right ..) (Nat.le_refl _)))

theorem Elementary.plus (a : Elementary s f) (b : Elementary s g) :
    Elementary s (fun z => f z + g z) :=
  a.pair b (· + ·) (c := 1) (fun u x y l r => by
    change x+y ≤ F 2 u
    have h : 2*u+1 ≤ F 2 u := F_ge_twice 1 _
    omega)

theorem Elementary.times (a : Elementary s f) (b : Elementary s g) :
    Elementary s (fun z => f z * g z) :=
  a.pair b (· * ·) (c := 1) (fun u _ _ l r =>
    Nat.le_trans (Nat.mul_le_mul l r) (Small.square_cost u))

theorem Elementary.power (a : Elementary s f) (b : Elementary s g) :
    Elementary s (fun z => f z ^ g z) :=
  a.pair b (· ^ ·) (c := 2) (fun u _ y l r =>
    Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ_of_le l) y)
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos u) (Nat.le_succ_of_le r)) (powerCost u)))

theorem Elementary.compose {β : Type} {u v : β → Nat} {p : α → β}
    (a : Elementary u v) (b : Elementary s (fun x => u (p x))) :
    Elementary s (fun x => v (p x)) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,g⟩ := b
  refine ⟨j+i,fun x => ?_⟩
  unfold budget
  rw [iterate_add]
  exact Nat.le_trans (h _) (mono (Nat.le_refl _) (Nat.le_refl _) (g x))
end LinearBVASS
