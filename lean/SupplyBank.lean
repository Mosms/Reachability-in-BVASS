import PlanBudget
namespace AckermannBVASS.Inventory
open Rows Rank Eliminate LinearBVASS Joint.Effective.Geometric

theorem strict_valid {sel : Fin n → Fin d} {H : Fin m → Effect d} {u : Vec m}
    (h : Directions.Valid sel H u) : Strict H (intVec (Directions.vector H u)) := by
  rw [← Directions.cast h]
  refine ⟨⟨_,rfl⟩,?_⟩
  intro a g
  obtain ⟨_,pos,proper⟩ := (criterion ..).mp g
  have nonneg := g.cone (intVec u) (fun i => Int.natCast_nonneg _)
  suffices ¬ 0 = dot a (weightedEffect H (intVec u)) by omega
  intro e
  apply proper
  intro i
  have h₁ := pos i
  have t := g.cone (addEffect (intVec u) (unitCoeff i (-1))) (by
    intro j
    have := h.1 j
    simp only [addEffect,intVec,unitCoeff]; split <;> omega)
  rw [show addEffect (intVec u) (unitCoeff i (-1)) = fun j =>
      intVec u j + unitCoeff i (-1) j from rfl,
    weightedEffect_add,weightedEffect_unit,swap,dot_add,dot_mul,swap (H i),
    swap (weightedEffect H (intVec u)),Int.neg_one_mul] at t
  omega

theorem supply_bank {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Binary (system T) →
      ∀ w : Effect d, (∀ i, (w i).natAbs ≤ s) → Strict (data T paths g o).H w →
      let R := budget (max 2 D) k s
      ∃ b : CycleBank (short T (height T)) p (data T paths g o).H w,
        b.period ≤ R ∧ ∀ i, volume (b.body i) ≤ R := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,u⟩ := bank_budget h
  refine ⟨i+j,?_⟩
  intro s d q T g o p t bin w l dir
  obtain ⟨plan,m,z,_⟩ := f g o p t
  have e := LinearBVASS.grow (max 2 D) i s
  have span (v) (a : EffectWalk (short T (height T)) p p v) :
      IntegerEffectSpan (data T paths g o).H (wordEffect v) := by
    obtain ⟨x,_,eq⟩ := all_heights T bin paths g o _ p v a
    exact ⟨x,eq⟩
  dsimp only
  unfold budget
  rw [iterate_add]
  exact u (Nat.le_trans t.ambient e) (Nat.le_trans t.dim e) m z
    (fun r => Nat.le_trans (l r) e) plan span dir
end AckermannBVASS.Inventory
