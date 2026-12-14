import FactorMax
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Small LinearBVASS Joint.Effective.Geometric

structure Prepared (T : Table D d q) (H : Fin m → Effect d) (w : Vec d) (p : Fin q) (s : Nat) : Prop where
  arity : m ≤ s
  size : ∀ i j, (H i j).natAbs ≤ s
  step : norm w ≤ s
  high : height T ≤ s
  cycles : ∃ b : CycleBank (short T (height T)) p H (intVec w), b.period ≤ s ∧
    b.buffer ≤ s ∧ ∀ i, volume (b.body i) ≤ s

theorem Prepared.up {T : Table D d q} {H : Fin m → Effect d}
    (a : Prepared T H w p s) (l : s ≤ t) : Prepared T H w p t := by
  obtain ⟨b,v,r,c⟩ := a.cycles
  exact ⟨Nat.le_trans a.arity l,fun i j => Nat.le_trans (a.size i j) l,
    Nat.le_trans a.step l,Nat.le_trans a.high l,b,Nat.le_trans v l,Nat.le_trans r l,
    fun i => Nat.le_trans (c i) l⟩

theorem prepare_bank {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Rank.Binary (system T) →
      let H := (data T paths g o).H
      ∀ (sel : Fin n → Fin d) {x}, Directions.choose sel H = some x →
        Prepared T H (Directions.vector H x) p (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,z⟩ := chosen_size
  obtain ⟨k,b⟩ := supply_bank h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id bufferMax := by unfold bufferMax; elem_nat
  obtain ⟨l,u⟩ := x.plus y
  refine ⟨i+j+k+l,?_⟩
  intro s d q n T g o p a bin H sel v e
  obtain ⟨_,m,abs,t⟩ := f g o p a
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) (i+j) s
  let R := budget (max 2 D) (i+j+k) s
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have cr : C ≤ R := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have br := Nat.le_trans bc cr
  have size : norm (Directions.vector H v) ≤ C := by
    apply Nat.le_trans (z (Nat.le_trans a.dim sb) m abs e).2
    unfold C budget; rw [iterate_add]
    exact mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨bank,per,vol⟩ := b g o p (a.up (Nat.le_trans sb bc)) bin
    (intVec (Directions.vector H v)) (fun j => by
      simpa [intVec] using Nat.le_trans (norm_covers (Directions.vector H v) j) size)
    (strict_valid (Directions.chosen _ _ e))
  have eq : budget (max 2 D) k C = R := by unfold R C budget; simp only [iterate_add]
  rw [eq] at per vol
  have v₁ : R+bufferMax R ≤ budget (max 2 D) (i+j+k+l) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (u R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have v₂ := Nat.le_trans (Nat.le_add_right ..) v₁
  exact ⟨Nat.le_trans m (Nat.le_trans br v₂),fun i j => Nat.le_trans (abs i j) (Nat.le_trans br v₂),
    Nat.le_trans size (Nat.le_trans cr v₂),Nat.le_trans t (Nat.le_trans br v₂),bank,
    Nat.le_trans per v₂,Nat.le_trans (buffer_bound (Nat.le_trans m br) vol)
      (Nat.le_trans (Nat.le_add_left ..) v₁),fun i => Nat.le_trans (vol i) v₂⟩
end AckermannBVASS.Inventory
