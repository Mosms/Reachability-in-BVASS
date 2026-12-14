import NormalLength
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank

theorem input_size (d : Nat) :
    Elementary Input.n (fun z : Input d => PlaneRank.size z.graph) :=
  (Input.states.plus Input.edges).plus Input.weight

theorem room_size (D : Nat) :
    ∃ j, ∀ {d}, d ≤ D → ∀ z : Input d, PlaneRank.size z.graph ≤ budget 2 j z.n := by
  induction D with
  | zero =>
    obtain ⟨j,g⟩ := input_size 0
    refine ⟨j,?_⟩
    intro d le
    have : d = 0 := by omega
    subst d; exact g
  | succ D ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,g⟩ := input_size (D+1)
    refine ⟨i+j,?_⟩
    intro d le z
    by_cases e : d = D+1
    · subst d
      exact Nat.le_trans (g z) (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
    exact Nat.le_trans (h (by omega) z) (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))

def Initial (D s : Nat) (A : List (Atom n)) :=
  ∀ a ∈ A, a.test.dimension ≤ D ∧ PlaneRank.size a.test.vass ≤ s

theorem fit_size (D k : Nat) : ∃ i, ∀ {s n} {A : List (Atom n)},
    Within D s k A → Initial D (budget 2 i s) A := by
  obtain ⟨j,h⟩ := room_size D
  refine ⟨D*k+j,?_⟩
  intro s n A l a m
  obtain ⟨d,n,r,v⟩ := l _ m
  refine ⟨d,Nat.le_trans (h d ⟨_,n,r⟩) ?_⟩
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_trans v (mono (Nat.le_refl _) (Nat.mul_le_mul_right _ (Nat.sub_le ..)) (Nat.le_refl _)))

def allowance (D k s : Nat) :=
  s * 3^(D*(budget 2 (D*k) s+1) + budget 2 (D*k) s)

theorem mass_le {A : List (Atom n)} (h : Within D s k A) (l : A.length ≤ s) :
    mass (budget 2 (D*k) s) A ≤ allowance D k s := by
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  apply PlaneRank.sum_map
  intro a m
  obtain ⟨d,_⟩ := h a m
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add (Nat.mul_le_mul_right _ d) (h a m).states)

theorem normalization_cost (D : Nat) : ∃ j,
    ∀ {n s r l} {A : List (Atom n)} {B : List (Atom r)}, Initial D s A →
      A.length ≤ s → n ≤ s → Steps A B l →
      let u := budget 2 j s
      Initial D u B ∧ l ≤ u ∧ r ≤ u ∧ B.length ≤ u := by
  obtain ⟨k,f⟩ := accommodates D
  obtain ⟨i,t⟩ := fit_size D k
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have g : Elementary id (budget 2 (D*k)) := ⟨_,fun _ => Nat.le_refl _⟩
  have a : Elementary id (allowance D k) := x.times ((LinearBVASS.fixed 3).power
    (((LinearBVASS.fixed D).times (g.plus (LinearBVASS.fixed 1))).plus g))
  have z : Elementary id (budget 2 i) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨j,w⟩ := ((z.plus x).plus a).plus (a.times (LinearBVASS.fixed (D+D)))
  refine ⟨j,?_⟩
  intro n s r l A B h m u e
  have inside : Within D s k A := fun b g => Space.start (h _ g).1 (h _ g).2
  obtain ⟨v,c,d,q⟩ := e.bound inside f
  have l' := Nat.le_trans (Nat.le_trans (Nat.le_add_right l _) c) (mass_le inside m)
  have p := Nat.mul_le_mul_right (D+D) l'
  have lim : budget 2 i s + s + allowance D k s + allowance D k s * (D+D) ≤ budget 2 j s := w s
  refine ⟨fun b g => ⟨(t v b g).1,Nat.le_trans (t v b g).2 (by omega)⟩,
    by omega,by omega,by omega⟩
end AckermannBVASS.Joint.Effective.Geometric
