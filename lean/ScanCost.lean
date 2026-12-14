import GuardCost
import GeometricOutput
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme PlaneRank

def cap (V : OrdinaryVASS d) (j : Nat) :=
  cutSize V.states + edgeSize V + (2*fare V+1)*((2*fare V+1)*1) +
    (2*fare V+3) + budget 2 j (PlaneRank.size V) + 1

theorem cap_cost (d j : Nat) : Elementary (@PlaneRank.size d) (fun V => cap V j) := by
  have x : Elementary (@PlaneRank.size d) (fun V => V.states) :=
    initial (by intro V; unfold PlaneRank.size; omega)
  have y : Elementary (@PlaneRank.size d) (fun V => V.edges.length) :=
    initial (by intro V; unfold PlaneRank.size; omega)
  have w : Elementary (@PlaneRank.size d) (fun V => UnaryPrune.W V) :=
    initial (by intro V; unfold PlaneRank.size; omega)
  have a := x.times (x.times (LinearBVASS.fixed 1))
  have c := a.plus (a.plus (x.times (x.times a)))
  have e := (((y.times (LinearBVASS.fixed (d*2+1+1+1))).plus (LinearBVASS.fixed 2)).plus w).plus
    (LinearBVASS.fixed 2)
  obtain ⟨i,h⟩ := Input.ticket (d := d)
  have t : Elementary (@PlaneRank.size d) (fun V => fare V) :=
    ⟨i,fun V => h ⟨V,_,room⟩⟩
  have b := (LinearBVASS.fixed 2).times t
  have u := b.plus (LinearBVASS.fixed 1)
  have z : Elementary (@PlaneRank.size d) (fun V => budget 2 j (PlaneRank.size V)) :=
    ⟨j,fun _ => Nat.le_refl _⟩
  exact ((((c.plus e).plus (u.times (u.times (LinearBVASS.fixed 1)))).plus
    (b.plus (LinearBVASS.fixed 3))).plus z).plus (LinearBVASS.fixed 1)

def BoundAt (d i : Nat) := ∀ {n s r} (V : OrdinaryVASS d) (ok : Rank V r)
    (p q : Fin V.states) (u v : Fin d → Fin n)
    {z : Express (atom V ok p q u v) (atom V ok p q u v).test.holds},
    PlaneRank.size V ≤ s → prepare V ok p q u v = .inl z →
    Limited (budget 2 i s) (budget 2 i s) z.val

theorem at_dim (d : Nat) : ∃ i, BoundAt d i := by
  obtain ⟨j,g⟩ := output_bound d
  obtain ⟨i,h⟩ := cap_cost d j
  refine ⟨i,?_⟩
  intro n s r V ok p q u v z l e
  have m := Nat.le_trans (h V) (mono (Nat.le_refl _) (Nat.le_refl _) l)
  change cap V j ≤ budget 2 i s at m
  dsimp only [cap] at m
  have flat (r : Rank V 2) : Limited (budget 2 i s) (budget 2 i s)
      (flatCase (atom V ok p q u v) r).val := by
    obtain ⟨t,le,f,b⟩ := (g V r p q u v).2
    unfold flatCase
    dsimp only
    rw [congr_val]
    refine ⟨show 1 ≤ _ from by omega,?_⟩
    intro c h
    obtain rfl := List.mem_singleton.mp h
    exact ⟨fun _ _ e => e,Nat.le_trans f (by omega),b.up (by omega)⟩
  unfold prepare at e
  split at e
  · cases e; apply flat
  split at e
  · cases e; apply flat
  split at e
  · cases d with
    | zero => omega
    | succ d =>
      dsimp [Nat.casesAuxOn] at e
      split at e
      · cases e; exact (limit_delete _ _ _ _ _ _ _).up (by omega) (by omega)
      contradiction
  cases e; exact (limit_cut _ _ _ _ _ _ _).up (by omega) (by omega)

theorem BoundAt.up (h : BoundAt d i) (le : i ≤ j) : BoundAt d j := by
  intro n s r V ok p q u v z l e
  have t := mono (Nat.le_refl 2) le (Nat.le_refl s)
  exact (h V ok p q u v l e).up t t

theorem dimension_cost (D : Nat) : ∃ i, ∀ d ≤ D, BoundAt d i := by
  induction D with
  | zero =>
    obtain ⟨i,g⟩ := at_dim 0
    exact ⟨i,fun d h => by have : d = 0 := by omega
                           subst d; exact @g⟩
  | succ D ih =>
    obtain ⟨i,h⟩ := ih
    obtain ⟨j,g⟩ := at_dim (D+1)
    refine ⟨i+j,?_⟩
    intro d le
    by_cases e : d = D+1
    · subst d; exact g.up (Nat.le_add_left ..)
    exact BoundAt.up (h d (by omega)) (Nat.le_add_right ..)

theorem scan_limit (D : Nat) : ∃ i, ∀ {n s} {A : List (Atom n)} {z : Preparation A},
    scan A = .inl z → Initial D s A → Limited (budget 2 i s) (budget 2 i s) z.lower.val := by
  obtain ⟨i,h⟩ := dimension_cost D
  refine ⟨i,?_⟩
  intro n s A z e t
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [scan] at e
    split at e
    · rename_i _ g
      cases e
      obtain ⟨l,m⟩ := t a List.mem_cons_self
      exact h _ l _ a.valid _ _ _ _ m g
    · split at e
      · rename_i _ g
        cases e
        exact ih g (fun _ m => t _ (List.mem_cons_of_mem _ m))
      contradiction
end AckermannBVASS.Joint.Effective.Geometric
