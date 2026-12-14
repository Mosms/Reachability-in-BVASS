import NormalizeRank
import DeletionCost
import QECost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS

theorem lex_drop {X Y : List Nat} (l : 3 ≤ r) (u : r ≤ m+2)
    (g : Y.count r < X.count r) (hi : ∀ j > r, Y.count j = X.count j) :
    List.Lex Nat.lt (counts Y m) (counts X m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [counts,counts]
    by_cases e : r = m+3
    · subst r; exact .rel g
    · rw [hi _ (by omega)]
      exact .cons (ih (by omega))

def Group (A : List (Atom n)) (B : List (Atom k)) :=
  (∀ a ∈ A, Normal a) ∧
  ∃ (L : LinearChart n) (inc : ∀ a ∈ A, ∀ x, L.holds x → (rule a).guard.holds x)
    (z : Split L A), select L A inc = .inl z ∧
    ∃ c ∈ z.lower.val, Normalize (update z.before z.after c) B

theorem Group.rank {A : List (Atom n)} {B : List (Atom k)} (g : Group A B) :
    ∃ t ∈ A, 3 ≤ t.rank ∧
      (B.map Atom.rank).count t.rank < (A.map Atom.rank).count t.rank ∧
      ∀ j > t.rank, (B.map Atom.rank).count j = (A.map Atom.rank).count j := by
  obtain ⟨ok,L,inc,z,e,c,hc,t⟩ := g
  have mem : z.item ∈ A := Eq.mp (congrArg (fun l => z.item ∈ l) z.eq.symm)
    (List.mem_append_right _ List.mem_cons_self)
  have h := select_decrease L A ok inc e c hc
  have w : ∀ a ∈ z.before ++ z.item::z.after, Normal a :=
    Eq.mp (congrArg (fun l => ∀ a ∈ l, Normal a) z.eq) ok
  have f := (t.preserve (protect_update (u := z.before) (v := z.after)
    (fun a m _ => w _ m) c h)).2
  have high (j) (le : z.item.rank ≤ j) :
      (B.map Atom.rank).count j =
        (z.before.map Atom.rank).count j + (z.after.map Atom.rank).count j :=
    (f j le).trans (count_low c h le)
  have eq := congrArg (List.map Atom.rank) z.eq
  refine ⟨z.item,mem,(ok _ mem).1,?_,?_⟩
  · rw [high _ (Nat.le_refl _),eq]; simp
  intro j le
  rw [high _ (Nat.le_of_lt le),eq]
  simp [show z.item.rank ≠ j by omega]

theorem Group.limits {A : List (Atom n)} {B : List (Atom k)}
    (g : Group A B) (h : ∀ a ∈ A, a.rank ≤ R) : ∀ b ∈ B, b.rank ≤ R := by
  obtain ⟨t,m,_,_,f⟩ := g.rank
  intro b l
  have ht := h _ m
  apply Nat.le_of_not_gt
  intro e
  have p : b.rank ∈ B.map Atom.rank := List.mem_map.mpr ⟨b,l,rfl⟩
  have q := List.count_pos_iff.mpr p
  rw [f b.rank (by omega)] at q
  obtain ⟨a,ha,g⟩ := List.mem_map.mp (List.count_pos_iff.mp q)
  have := h a ha; omega

theorem Group.falls {A : List (Atom n)} {B : List (Atom k)}
    (g : Group A B) (h : ∀ a ∈ A, a.rank ≤ m+2) :
    List.Lex Nat.lt (counts (B.map Atom.rank) m) (counts (A.map Atom.rank) m) := by
  obtain ⟨t,m,l,u,f⟩ := g.rank
  exact lex_drop l (h t m) u f
end AckermannBVASS.Joint.Effective.Geometric
