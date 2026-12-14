import PositiveSize
namespace AckermannBVASS.Inventory
open LinearBVASS Rows Rank Small Joint.Effective.Geometric

theorem request_run {E : Fin q → Fin q → Effect d → Prop} {H : Fin m → Effect d}
    (b : CycleBank E p H w) (l : ∀ i, volume (b.body i) ≤ s) (c : List (Fin (m+m+1))) :
    EffectWalk E p p (c.flatMap b.body) ∧ volume (c.flatMap b.body) ≤ c.length*s := by
  induction c with
  | nil => exact ⟨.nil,by simp [volume,wordMagnitude]⟩
  | cons i c ih =>
    rw [List.flatMap_cons,volume_append,List.length_cons,Nat.succ_mul,Nat.add_comm (c.length*s) s]
    exact ⟨(b.closed i).append ih.1,Nat.add_le_add (l i) ih.2⟩

def negativeCost (s : Nat) := s*baseFactor s*(s*s)*s

theorem negative_small {E : Fin q → Fin q → Effect d → Prop} {H : Fin m → Effect d}
    (b : CycleBank E p H (intVec w)) (l : ∀ i, volume (b.body i) ≤ s)
    (d₁ : d ≤ s) (t : m ≤ s) (h : ∀ i j, (H i j).natAbs ≤ s)
    (lat : IntegerEffectSpan H a) (pos : ∀ j, 0 < a j) (bound : ∀ j, (a j).natAbs ≤ s)
    {sel : Fin n → Fin d} (dir : Tail.Direction sel w) :
    ∃ u, EffectWalk E p p u ∧ (∀ j, wordEffect u (sel j) < 0) ∧ volume u ≤ negativeCost s := by
  obtain ⟨c,e,g⟩ := short_codes lat.neg.to_signed
  obtain ⟨v,r⟩ := request_run b l c
  refine ⟨_,v,?_,Nat.le_trans r (Nat.mul_le_mul_right _ (Nat.le_trans g ?_))⟩
  · intro j
    rw [b.request_effect,e]
    simpa [addEffect,scaleEffect,intVec,negEffect,(dir _).mpr ⟨j,rfl⟩] using pos (sel j)
  have f : factor H ≤ baseFactor s := by
    apply Nat.le_trans (factor_bound h)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) d₁)
    apply power_expand _ d₁ (Nat.succ_pos _)
    width_mono
  exact Nat.mul_le_mul (Nat.mul_le_mul t f) (Nat.le_trans
    (edge_upper _ (M := s) (fun i => by simpa [negEffect] using bound i))
    (Nat.mul_le_mul_right _ d₁))

theorem selected_negative {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Binary (system T) →
      let H := (data T paths g o).H
      Pump.Positive H → ∀ (sel : Fin n → Fin d) {x}, Directions.choose sel H = some x →
        ∃ u, EffectWalk (short T (height T)) p p u ∧ (∀ j, wordEffect u (sel j) < 0) ∧
          volume u ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,a⟩ := chosen_size
  obtain ⟨k,b⟩ := positive_small
  obtain ⟨l,c⟩ := supply_bank h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have e : Elementary id negativeCost := by unfold negativeCost baseFactor; elem_nat
  obtain ⟨r,y⟩ := e
  refine ⟨i+(j+k)+l+r,?_⟩
  intro s d q n T g o p t bin H pos sel u m
  obtain ⟨_,len,z,_⟩ := f g o p t
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) (i+(j+k)) s
  let R := budget (max 2 D) (i+(j+k)+l) s
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have cr : C ≤ R := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have pad (n) (v : n ≤ j+k) : budget 2 n B ≤ C := by
    unfold C budget; rw [iterate_add]
    exact mono (Nat.le_max_left ..) v (Nat.le_refl _)
  have d₁ := Nat.le_trans t.dim sb
  have size := Nat.le_trans (a d₁ len z m).2 (pad j (by omega))
  have valid := Directions.chosen _ _ m
  obtain ⟨bank,_,lim⟩ := c g o p (t.up (Nat.le_trans sb bc)) bin
    (intVec (Directions.vector H u)) (fun j => by simpa [intVec] using Nat.le_trans (norm_covers (Directions.vector H u) j) size) (strict_valid valid)
  have budgetLimit : budget (max 2 D) l C = R := by unfold R C budget; simp only [iterate_add]
  rw [budgetLimit] at lim
  obtain ⟨v,lat,big,w⟩ := b d₁ len z pos
  have br := Nat.le_trans bc cr
  obtain ⟨u,e,neg,le⟩ := negative_small bank lim (Nat.le_trans d₁ br) (Nat.le_trans len br)
    (fun i j => Nat.le_trans (z i j) br) lat big
    (fun i => Nat.le_trans (w i) (Nat.le_trans (pad k (by omega)) cr)) (Directions.direction valid)
  refine ⟨_,e,neg,Nat.le_trans le ?_⟩
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (y R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Inventory
