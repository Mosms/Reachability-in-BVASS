import SelectedDecrease
namespace AckermannBVASS.Joint.Effective.Geometric

theorem prepare_bad (a : Atom n) {z : Express a a.test.holds}
    (e : prepare a.test.vass a.valid a.test.source a.test.target a.test.input a.test.output = .inl z) :
    ¬ Normal a := by
  obtain ⟨⟨d,V,p,q,i,o⟩,r,g⟩ := a
  intro h
  have lr : 3 ≤ r := h.1
  have ld : 3 ≤ d := h.2.1
  have c : strong V = true := (strong_spec V).mpr h.2.2.1
  have live : active V := h.2.2.2
  cases d with
  | zero => omega
  | succ d =>
    have f : (List.finRange (d+1)).find? (inert V) = none := List.find?_eq_none.mpr
      (fun j _ t => (inert_spec ..).mp t (live j))
    unfold prepare at e
    dsimp only at e
    simp only [show ¬r ≤ 2 by omega,show ¬d+1 ≤ 2 by omega,c,↓reduceDIte] at e
    dsimp [Nat.casesAuxOn] at e
    split at e
    · rename_i j eq; rw [f] at eq; contradiction
    contradiction

theorem scan_bad {A : List (Atom n)} {z : Preparation A} (e : scan A = .inl z) :
    ¬ Normal z.item := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [scan] at e
    split at e
    · rename_i _ g
      cases e
      exact prepare_bad a g
    · split at e
      · rename_i _ g
        cases e
        exact ih g
      contradiction

def Protected (A : List (Atom n)) (r : Nat) := ∀ a ∈ A, r ≤ a.rank → Normal a

theorem protect_update {u v : List (Atom n)} {a : Atom n}
    (ok : ∀ b ∈ u++a::v, r ≤ b.rank → Normal b)
    (c : Case a) (low : ∀ b ∈ c.list, b.rank < r) : Protected (update u v c) r := by
  intro b m le
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨t,g,rfl⟩ := List.mem_map.mp m
      exact ok t (List.mem_append_left _ g) le
    exact False.elim (Nat.not_lt.mpr le (low _ m))
  · obtain ⟨t,g,rfl⟩ := List.mem_map.mp m
    exact ok t (List.mem_append_right _ (List.mem_cons_of_mem _ g)) le

theorem count_low {u v : List (Atom n)} {a : Atom n}
    (c : Case a) (low : ∀ b ∈ c.list, b.rank < r) (le : r ≤ j) :
    ((update u v c).map Atom.rank).count j =
      (u.map Atom.rank).count j + (v.map Atom.rank).count j := by
  have no : j ∉ c.list.map Atom.rank := by
    intro m
    obtain ⟨b,g,rfl⟩ := List.mem_map.mp m
    exact Nat.not_lt.mpr le (low b g)
  rw [ranks,List.count_append,List.count_append,List.count_eq_zero_of_not_mem no,Nat.add_zero]

inductive Normalize : {n : Nat} → List (Atom n) → {k : Nat} → List (Atom k) → Prop where
  | stop : Normalize A A
  | more {A : List (Atom n)} {z : Preparation A} (e : scan A = .inl z)
      (c : Case z.item) (m : c ∈ z.lower.val) :
      Normalize (update z.before z.after c) B → Normalize A B

theorem Normalize.preserve {A : List (Atom n)} {B : List (Atom k)}
    (t : Normalize A B) (ok : Protected A r) :
    Protected B r ∧ ∀ j ≥ r, (B.map Atom.rank).count j = (A.map Atom.rank).count j := by
  induction t with
  | stop => exact ⟨ok,fun _ _ => rfl⟩
  | @more _ _ n A z e c m _ ih =>
    have a : Protected (z.before ++ z.item :: z.after) r := Eq.mp (congrArg (Protected · r) z.eq) ok
    have l : z.item.rank < r := Nat.lt_of_not_ge fun le => scan_bad e
      (a _ (List.mem_append_right _ List.mem_cons_self) le)
    have g (b) (h : b ∈ c.list) : b.rank < r := by
      have aux {x y : Level} (g : Less x y) : x.1 ≤ y.1 := by
        cases g with
        | left _ _ lt => exact Nat.le_of_lt lt
        | right => exact Nat.le_refl _
      exact Nat.lt_of_le_of_lt (aux (c.small b h)) l
    obtain ⟨p,h⟩ := ih (protect_update a c g)
    refine ⟨p,fun j le => ?_⟩
    rw [h j le,count_low c g le]
    have eq := congrArg (fun L => (L.map Atom.rank).count j) z.eq
    rw [eq]
    simp [List.count_append,show z.item.rank ≠ j by omega]
end AckermannBVASS.Joint.Effective.Geometric
