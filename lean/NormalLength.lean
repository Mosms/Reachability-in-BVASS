import NormalShape
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS

def Within (D s k : Nat) (A : List (Atom n)) := ∀ a ∈ A, Space D s k a.test.vass

theorem scan_shape {A : List (Atom n)} {z : Preparation A} (e : scan A = .inl z)
    (h : Within D s k A) (f : Accommodates D k) : Shape D s k z.lower.val := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [scan] at e
    split at e
    · rename_i _ g
      cases e
      exact shape_prepare a (h _ List.mem_cons_self) f g
    · split at e
      · rename_i _ g
        cases e
        exact ih g (fun _ m => h _ (List.mem_cons_of_mem _ m))
      contradiction

def mass (U : Nat) (A : List (Atom n)) :=
  (A.map fun a => 3^level U a.test.vass).sum

theorem update_mass (u v : List (Atom n)) {a : Atom n} (c : Case a)
    (h : c.list.length ≤ 2)
    (l : ∀ b ∈ c.list, level U b.test.vass < level U a.test.vass) :
    mass U (update u v c) < mass U (u++a::v) := by
  have small : mass U c.list < 3^level U a.test.vass := by
    cases g : level U a.test.vass with
    | zero =>
      have e : c.list = [] := List.eq_nil_iff_forall_not_mem.mpr (fun b m => by
        have := l b m; omega)
      simp [e,mass]
    | succ i =>
      have h' : mass U c.list ≤ 2*3^i :=
        Nat.le_trans (PlaneRank.sum_map _ _ (fun b m =>
          Nat.pow_le_pow_right (by decide) (show level U b.test.vass ≤ i by have := l b m; omega)))
          (Nat.mul_le_mul_right _ h)
      have := Nat.pow_pos (n := i) (by decide : 0 < 3)
      rw [Nat.pow_succ]; omega
  simp only [update,mass,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    List.map_map,Function.comp_def,Atom.shift,PathTest.rename] at small ⊢
  omega

theorem update_within {u v : List (Atom n)} {a : Atom n} (c : Case a)
    (h : Within D s k (u++a::v)) (g : Within D s k c.list) :
    Within D s k (update u v c) := by
  intro b m
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨t,l,rfl⟩ := List.mem_map.mp m
      exact h t (List.mem_append_left _ l)
    exact g _ m
  obtain ⟨t,l,rfl⟩ := List.mem_map.mp m
  exact h t (List.mem_append_right _ (List.mem_cons_of_mem _ l))

inductive Steps : {n : Nat} → List (Atom n) → {k : Nat} → List (Atom k) → Nat → Prop where
  | stop : Steps A A 0
  | more {A : List (Atom n)} {z : Preparation A} (e : scan A = .inl z)
      (c : Case z.item) (m : c ∈ z.lower.val) :
      Steps (update z.before z.after c) B t → Steps A B (t+1)

theorem Steps.bound {A : List (Atom n)} {B : List (Atom r)} (t : Steps A B l)
    (h : Within D s k A) (f : Accommodates D k) :
    Within D s k B ∧ l + mass (budget 2 (D*k) s) B ≤ mass (budget 2 (D*k) s) A ∧
    r ≤ n+l*(D+D) ∧ B.length ≤ A.length+l := by
  induction t with
  | stop => exact ⟨h,by simp,by simp,by simp⟩
  | @more _ _ l n A z e c m _ ih =>
    obtain ⟨dim,len,all⟩ := scan_shape e h f c m
    have h' : Within D s k (z.before++z.item::z.after) :=
      Eq.mp (congrArg (Within D s k) z.eq) h
    have a := (h' _ (List.mem_append_right _ List.mem_cons_self)).1
    obtain ⟨g,b,u,v⟩ := ih (update_within c h' (fun i mi => (all i mi).1))
    have w := update_mass z.before z.after c len (fun i mi => (all i mi).2)
    rw [← z.eq] at w
    have x := congrArg List.length z.eq
    simp only [update,List.length_append,List.length_map,List.length_cons] at v x
    rw [Nat.succ_mul]
    exact ⟨g,by omega,by omega,by omega⟩
end AckermannBVASS.Joint.Effective.Geometric
