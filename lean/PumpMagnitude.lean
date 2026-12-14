import PumpRadius
import MassSize
namespace AckermannBVASS.Pump
open Rows Siblings Inventory Joint.Effective.Geometric LinearBVASS

variable {T : Table D d q} {solve : Unary.Solver D d}

theorem net_step {p r : Fin q} (e : (net solve T k).edge p r a)
    (h : tableBound solve T R) (l : k ≤ R) (m : ∀ z ∈ samples solve T k, norm z.2 ≤ R) :
    short T R p r a ∧ edgeMagnitude a ≤ d*(R+R) := by
  have v : BoundedLifts id (withLeaves T []) (samples solve T k) R := by
    intro z t
    have s := m z t
    obtain ⟨i,_,f⟩ := List.mem_flatMap.mp t
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp f
    have a := Inventory.small_up ((Height.roots_spec ..).mp c.base_mem) l
    exact ⟨_,by simpa [withLeaves] using a,s,rfl⟩
  obtain ⟨⟨i,j,b⟩,mem,eq⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
  obtain ⟨w,t,g,u⟩ := reverse_short h v (p := j) (r := i) (a := b) mem
  have y : negEffect b = w := by funext j; simp [negEffect,u]
  rw [y]
  exact ⟨by simpa [withLeaves] using t,g⟩

theorem net_walk {p r : Fin q} (e : EffectWalk (net solve T k).edge p r u)
    (h : tableBound solve T R) (l : k ≤ R) (m : ∀ z ∈ samples solve T k, norm z.2 ≤ R) :
    EffectWalk (short T R) p r u ∧ wordMagnitude u ≤ u.length*(d*(R+R)) := by
  induction e with
  | nil => exact ⟨.nil,Nat.zero_le _⟩
  | cons e _ ih =>
    obtain ⟨t,a⟩ := net_step e h l m
    refine ⟨.cons t ih.1,?_⟩
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add a ih.2

theorem net_bound {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q i} {T : Table D d q} {p r : Fin q} {u : List (Effect d)},
      TableSize s T → i ≤ s → u.length ≤ i →
      EffectWalk (net (Family.solver paths) T i).edge p r u →
      let R := budget (max 2 D) k s
      EffectWalk (short T R) p r u ∧ volume u ≤ R := by
  obtain ⟨j,f⟩ := roots_cost h
  obtain ⟨k,g⟩ := tag_size h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,b⟩ := x.plus (x.times (x.times (x.plus x)))
  refine ⟨j+k+l,?_⟩
  intro s d q i T p r u a le v path
  let R := budget (max 2 D) (j+k) s
  have lim := LinearBVASS.grow (max 2 D) (j+k) s
  have e : budget (max 2 D) k s ≤ R :=
    mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
  have tb : tableBound (Family.solver paths) T R := by
    obtain ⟨r,t⟩ := table_rows a
    exact ⟨fun x m i => Nat.le_trans ((g r).1 x m i) e,
      fun p x m i => Nat.le_trans ((g (t p)).1 x m i) e⟩
  have z (u) (v : u ∈ samples (Family.solver paths) T i) : norm u.2 ≤ R := by
    obtain ⟨p,_,t⟩ := List.mem_flatMap.mp v
    obtain ⟨c,q,rfl⟩ := List.mem_map.mp t
    obtain ⟨w,r,rfl⟩ := List.mem_map.mp q
    exact Nat.le_trans ((f a le p).2 _ r).2.1
      (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  obtain ⟨run,w⟩ := net_walk path tb (Nat.le_trans le lim) z
  have c : R+R*(R*(R+R)) ≤ budget (max 2 D) (j+k+l) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have len := Nat.le_trans v (Nat.le_trans le lim)
  exact ⟨Tail.enlarge (Nat.le_trans (Nat.le_add_right ..) c) run,
    Nat.le_trans (Nat.add_le_add len (Nat.le_trans w
      (Nat.mul_le_mul len (Nat.mul_le_mul_right _ (Nat.le_trans a.dim lim))))) c⟩

theorem words_bound {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n i} {T : Table D d q} {sel : Fin n → Fin d} {p u},
      TableSize s T → i ≤ s → u ∈ words (Family.solver paths) T sel p i →
      let R := budget (max 2 D) k s
      EffectWalk (short T R) p p u ∧ volume u ≤ R := by
  obtain ⟨k,f⟩ := net_bound h
  refine ⟨k,?_⟩
  intro s d q n i T sel p u a le m
  obtain ⟨v,path,_⟩ := (words_spec ..).mp m
  exact f a le v path
end AckermannBVASS.Pump
