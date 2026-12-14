import RenameCost
import NormalCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme PlaneRank Invariant
variable {a : Atom n} {X Y : Vec n → Prop}

def Limited (l b : Nat) (L : List (Case a)) :=
  L.length ≤ l ∧ ∀ c ∈ L, Injective c.free ∧ Sized b c.guard

theorem Limited.up {L : List (Case a)} (h : Limited l b L) (u : l ≤ t) (v : b ≤ s) :
    Limited t s L :=
  ⟨Nat.le_trans h.1 u,fun c m => ⟨(h.2 c m).1, (h.2 c m).2.up v⟩⟩

theorem limit_index {F : Fin r → Vec n → Prop} (each : ∀ i, Express a (F i))
    (g : ∀ i, Limited l b (each i).val) : Limited (r*l) b (indexed each).val := by
  constructor
  · exact Nat.le_trans (flat_bound (List.finRange r) (fun i => (each i).val) (fun i => (g i).1))
      (by simp)
  intro c m
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp m
  exact (g i).2 _ h

theorem limit_guard (P : Prop) [Decidable P] (h : Express a X) (g : Limited l b h.val) :
    Limited l b (guard P h).val := by
  unfold guard; by_cases e : P
  · simp only [e,↓reduceDIte,congr_val]; exact g
  simp only [e,↓reduceDIte]
  exact ⟨Nat.zero_le _,fun _ m => False.elim (List.not_mem_nil m)⟩

theorem limit_or (h : Express a X) (u : Express a Y) (g : Limited l b h.val)
    (v : Limited r b u.val) : Limited (l+r) b (h.or u).val := by
  cases h; cases u
  constructor
  · exact Nat.le_trans (Nat.le_of_eq List.length_append) (Nat.add_le_add g.1 v.1)
  intro c m
  exact (List.mem_append.mp m).elim (g.2 c) (v.2 c)

theorem limit_one (t : Atom n) (small : Less t.level a.level) (P : Presburger n) (g : Sized b P) :
    Limited 1 b (one t small P).val := by
  unfold one; rw [congr_val]
  refine ⟨Nat.le_refl _,?_⟩
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨fun _ _ e => e,g⟩

theorem slack_limit (i o : Fin n) (u v : Fin (k+1)) :
    Sized (k+3) (slackGuard i o u.val v.val) := by
  simp [Sized,slackGuard,nodes,BitsOk,SmallTerm,coord,coordinateRow,AffineTerm.add,AffineTerm.scale]
  refine ⟨⟨by omega,?_⟩,by omega,?_⟩
  all_goals try (intro j; split)
  all_goals (repeat' split)
  all_goals omega

theorem limit_delete {V : OrdinaryVASS (d+1)} {j : Fin (d+1)}
    (conn : Strong V) (zero : ¬ Visible V j)
    (ok : Rank V r) (p q : Fin V.states) (i o : Fin (d+1) → Fin n) :
    Limited ((2*fare V+1)*((2*fare V+1)*1)) (2*fare V+3) (normalize conn zero ok p q i o).val := by
  unfold normalize
  dsimp only
  rw [congr_val]
  apply limit_index; intro u
  apply limit_index; intro v
  apply limit_one; exact slack_limit _ _ u v
section
variable (V : OrdinaryVASS d) (ok : Rank V r)
  (p q : Fin V.states) (i j : Fin d → Fin n)

theorem limit_within (L : List (Fin V.states)) (le : L.length < V.states) (hb : 1 ≤ b) :
    Limited (V.states*(V.states*1)) b (Effective.within V ok p q i j L le).val := by
  unfold Effective.within
  refine Limited.up (l := L.length*(L.length*1)) (b := b) ?_
    (Nat.mul_le_mul (Nat.le_of_lt le) (Nat.mul_le_mul_right 1 (Nat.le_of_lt le))) (Nat.le_refl _)
  apply limit_index; intro u
  apply limit_index; intro v
  apply limit_guard; apply limit_guard
  unfold simple; rw [congr_val]
  apply limit_one
  exact ⟨hb,Nat.zero_le _,fun _ => Nat.zero_le _⟩

def edgeSize (V : OrdinaryVASS d) := V.edges.length*(d*2+1+1+1)+2+UnaryPrune.W V+2

theorem limit_bridge (C : Cut V) (u l : Fin C.left.length) (b v : Fin C.right.length) :
    Limited 1 (edgeSize V) (Effective.bridge V ok p q i j C u l b v).val := by
  unfold Effective.bridge
  dsimp only
  rw [congr_val]
  unfold two
  rw [congr_val]
  refine ⟨Nat.le_refl _,?_⟩
  intro c m
  obtain rfl := List.mem_singleton.mp m
  dsimp only
  refine ⟨?_,(transition_size V _ _).rename ?_⟩ <;>
    intro x y e <;> apply Fin.ext <;> simpa using congrArg Fin.val e

def cutSize (s : Nat) := s*(s*1)+(s*(s*1)+s*(s*(s*(s*1))))

theorem limit_congr (g : Express a X) (e : ∀ x, X x ↔ Y x)
    (t : Limited l b g.val) : Limited l b (g.congr e).val := by
  rw [congr_val]; exact t

theorem limit_cut (no : ¬ Strong V) :
    Limited (cutSize V.states) (edgeSize V) (Effective.separate V ok p q i j no).val := by
  unfold Effective.separate
  dsimp only
  apply limit_congr
  apply limit_or
  · apply limit_within; unfold edgeSize; omega
  apply limit_or
  · apply limit_within; unfold edgeSize; omega
  rw [congr_val]
  let C := cut V no
  refine Limited.up (b := edgeSize V) ?_ (Nat.mul_le_mul (Nat.le_of_lt C.l)
    (Nat.mul_le_mul (Nat.le_of_lt C.l) (Nat.mul_le_mul (Nat.le_of_lt C.r) (Nat.mul_le_mul_right 1 (Nat.le_of_lt C.r))))) (Nat.le_refl _)
  apply limit_index; intro u
  apply limit_index; intro l
  apply limit_index; intro b
  apply limit_index; intro v
  apply limit_guard; apply limit_guard
  apply limit_bridge
end
end AckermannBVASS.Joint.Effective.Geometric
