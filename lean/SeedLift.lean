import CosetCost
namespace AckermannBVASS.Inventory
open Rows Siblings Tail

variable {T : Table D d q} {H : Fin m → Effect d} {sel : Fin n → Fin d}
    {z : Mark q n} {b : Vec n} {w : Vec d}

theorem seed_small (C : List (Mark q d)) (r : Height.small (system T) k p x) :
    Height.small (system (withLeaves T C)) k p x := by
  obtain ⟨u,e,v,l⟩ := r
  exact ⟨u,e,withLeaves_valid C u v,l⟩

theorem seed_walk (C : List (Mark q d)) (r : EffectWalk (short T k) p y u) :
    EffectWalk (short (withLeaves T C) k) p y u := by
  induction r with
  | nil => exact .nil
  | cons e _ ih =>
    apply EffectWalk.cons _ ih
    rcases e with l | ⟨s,a,x,m,t,rfl⟩
    · exact .inl (rule_inclusion C l)
    exact .inr ⟨s,a,x,m.imp (rule_inclusion C) (rule_inclusion C),seed_small C t,rfl⟩

def seed_bank (C : List (Mark q d)) (g : CycleBank (short T k) p H a) :
    CycleBank (short (withLeaves T C) k) p H a :=
  ⟨g.period,g.positive,g.body,fun i => seed_walk C (g.closed i),g.exactEffect⟩

theorem seed_routes (C : List (Mark q d)) (g : Routes sel T b p h l) :
    Routes sel (withLeaves T C) b p h l := by
  constructor
  · intro r
    obtain ⟨v,t,u⟩ := g.conn r
    exact ⟨v,seed_walk C t,u⟩
  intro r
  obtain ⟨v,t,u⟩ := g.neg r
  exact ⟨v,seed_walk C t,u⟩

theorem projection_volume (sel : Fin n → Fin d) (u : List (Effect d)) :
    wordMagnitude (u.map (Tail.mask sel)) ≤ n*wordMagnitude u := by
  induction u with
  | nil => simp [wordMagnitude]
  | cons a u ih =>
    change edgeMagnitude (Tail.mask sel a) + wordMagnitude (u.map (Tail.mask sel)) ≤
      n*(edgeMagnitude a + wordMagnitude u)
    rw [Nat.mul_add]
    exact Nat.add_le_add (edge_upper _ (fun j => edge_abs_le a (sel j))) ih

open LinearBVASS Joint.Effective.Geometric
theorem route_budget {paths : Family.Paths D} (h : Joint.Effective.Geometric.PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      Joint.Effective.Geometric.TableSize s T → n ≤ s → Rank.Binary (system T) →
      let H := (data T paths g o).H
      ∀ (N : Residue.Network T H) (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin d) {x}, Directions.Valid sel H x →
        let R := LinearBVASS.budget (max 2 D) k s
        Routes sel T (project sel (Directions.demand (Family.solver paths) N tour pos)) p R R := by
  obtain ⟨i,f⟩ := Pump.paid_cost h
  obtain ⟨j,z⟩ := inventory_tags h
  have x : LinearBVASS.Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  have y : LinearBVASS.Elementary id (fun s : Nat => s+routeMax s+s*routeMax s+maxHeight s) := by
    unfold routeMax graphWeight maxHeight; elem_nat
  obtain ⟨k,b⟩ := y
  refine ⟨i+j+k,?_⟩
  intro s d q n T g o p a l bin H N tour pos sel x v
  let B := budget (max 2 D) (i+j) s
  let R := budget (max 2 D) (i+j+k) s
  have sb : s ≤ B := LinearBVASS.grow ..
  have r : B+routeMax B+B*routeMax B+maxHeight B ≤ R := by
    unfold R budget; rw [iterate_add]
    exact Nat.le_trans (b B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  constructor
  · intro t
    obtain ⟨u,e,c⟩ := base_routes T paths p t g
    have j₁ : budget (max 2 D) j s ≤ B := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
    obtain ⟨len₀,tag₀⟩ := z a
    have wt := graph_weight (Nat.le_trans a.dim sb) (Nat.le_trans len₀ j₁)
      (fun _ m => tag_fits_up (tag₀ _ m) j₁)
    have q₁ := Nat.le_trans a.states sb
    have lim : volume u ≤ routeMax B := Nat.le_trans c
      (Nat.add_le_add q₁ (Nat.mul_le_mul q₁ wt))
    have h₁ : height T ≤ maxHeight B :=
      bound_size (a.up sb) (zero d) (Joint.norm_upper _ (fun _ => Nat.zero_le _))
    have w := Nat.le_trans (projection_volume sel u)
      (Nat.mul_le_mul (Nat.le_trans l sb) (Nat.le_trans (Nat.le_add_left ..) lim))
    unfold volume at lim
    exact ⟨u,enlarge (by omega) e,by omega,by omega,by omega⟩
  intro t
  have le : budget (max 2 D) i s ≤ R :=
    mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  obtain ⟨u,e,d,c,m,w⟩ := Pump.paid_negative _ N tour pos (f g o a bin pos) v t
  exact ⟨u,enlarge le e,d,c,Nat.le_trans m le,Nat.le_trans w le⟩
end AckermannBVASS.Inventory
