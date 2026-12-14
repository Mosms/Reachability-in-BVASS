import SharedBank
namespace AckermannBVASS.Inventory
open Rows Joint UnaryPrune

variable (T : Table D d q) (paths : Family.Paths D)
local notation "V" => baseGraph T paths

theorem to_short {p r : Fin q} (e : (V).edge p r a) : short T (height T) p r a := by
  obtain ⟨t,mem,h⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj h
  exact (lifted_spec T (height T) ..).mp
    ⟨t.row,row_mem T paths mem,rfl,rfl,t.colour.base,t.colour.base_mem,rfl⟩

theorem base_short {p r : Fin q} (e : EffectWalk (V).edge p r u) :
    EffectWalk (short T (height T)) p r u := by
  induction e with
  | nil => exact .nil
  | cons e _ ih => exact .cons (to_short T paths e) ih

theorem base_strong (g : Dimension.Strong T) : Joint.Strong V := by
  intro p r
  obtain ⟨w,t⟩ := g p r
  induction t with
  | nil => exact ⟨[],.nil⟩
  | @cons i j a r u e _ ih =>
    obtain ⟨v,h⟩ := ih
    have one : ∃ b, short T (height T) i j b := by
      rcases e with e | ⟨s,b,y,m,run,rfl⟩
      · exact ⟨_,.inl e⟩
      obtain ⟨x,w⟩ := Store.productive (Family.solver paths) (Rank.sound (fun _ _ h => h) run)
      exact ⟨_,.inr ⟨s,b,x,m,(Height.roots_spec ..).mp w,rfl⟩⟩
    obtain ⟨b,u⟩ := one
    obtain ⟨c,e,_⟩ := base_approx T paths g i u
    exact ⟨c::v,.cons e h⟩

def cycleSize (G : OrdinaryVASS d) := G.shortCycles.length*(G.states+G.states+G.states)*(1+W G)

theorem tour_volume {G : OrdinaryVASS d} (p : Fin G.states) (c : Joint.Strong G)
    (x : Vec G.shortCycles.length) (h : ∀ i, x i ≤ M) :
    volume (tourWord p c x) ≤ cycleSize G*(M+1) := by
  have l := tour_len p c x h
  have m := PlaneRank.mass_le (tour_walk p c x)
  have a : G.states + M*G.states + G.states ≤ (G.states+G.states+G.states)*(M+1) := by
    rw [Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.mul_comm M]; omega
  have t := Nat.le_trans l (Nat.mul_le_mul_left G.shortCycles.length a)
  rw [← Nat.mul_assoc] at t
  rw [cycleSize,Nat.mul_right_comm _ _ (M+1)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ t)
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.le_refl _) m

theorem loop_plan (c : Joint.Strong V) (o : Fin q) :
    TourPlan D (short T (height T)) o (V).generators (cycleSize V) := by
  refine ⟨_,base_short T paths (tour_walk o c (zero _)),?_,?_⟩
  · simpa using tour_volume o c (zero _) (M := 0) (fun _ => Nat.le_refl _)
  intro M u v _ l g
  refine ⟨[],Nat.zero_le _,by simp,⟨0,by simp⟩,?_⟩
  intro k _
  let z := fun i => u i + k*v i
  have h (i) : z i ≤ M+k*M := Nat.add_le_add (l i) (Nat.mul_le_mul_left _ (g i))
  refine ⟨_,base_short T paths (tour_walk o c z),?_,?_⟩
  · apply Nat.le_trans (tour_volume o c z h)
    rw [rayCost,Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    rw [Nat.mul_succ,Nat.succ_mul,Nat.mul_comm k]; omega
  apply (tour_effect o c z).trans
  have eq : intVec z = fun i => (u i : Int) + k*(v i : Int) := by funext i; simp [z,intVec]
  rw [eq]
end AckermannBVASS.Inventory
