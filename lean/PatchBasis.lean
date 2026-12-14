import JobsBound
namespace AckermannBVASS.Inventory
open Rows Siblings LinearBVASS Joint Joint.Effective.Geometric
theorem early_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (sel : Fin n → Fin d) (b : Vec n)
      (M : List (Mark q n)), TableSize s T → n ≤ s → norm b ≤ s → M.length ≤ s →
      (∀ z ∈ M, norm z.2 ≤ s) →
      UnaryPrune.Sized (basis (Family.solver paths) sel T b M) (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := tag_size h
  obtain ⟨j,g⟩ := reverse_budget h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id graphSize := by unfold graphSize; elem_nat
  obtain ⟨k,c⟩ := y
  have y₁ : Elementary id pathLimit := by unfold pathLimit; elem_nat
  have y₂ : Elementary id coverSize := by unfold coverSize; elem_nat
  obtain ⟨r,w⟩ := y₂
  refine ⟨i+j+k+r,?_⟩
  intro s d q n T sel b M a l v len sm
  let R := budget (max 2 D) (i+j) s
  let U := budget (max 2 D) (i+j+k) s
  have sr : s ≤ R := LinearBVASS.grow ..
  have su : s ≤ U := LinearBVASS.grow ..
  have u : graphSize R ≤ U := by
    unfold U budget; rw [iterate_add]
    exact Nat.le_trans (c R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  let S := Family.solver (d := d) paths
  have tags {A : Unary.Input D d q} (b : UnaryRows s A) : (Unary.tags S A).length ≤ R :=
    Nat.le_trans (f b).2 (mono (Nat.le_refl _) (by omega) (Nat.le_refl _))
  obtain ⟨p,t⟩ := table_rows a
  have edges : (graph S sel T M).edges.length ≤ R+R*R := by
    simp only [graph,List.length_append]
    apply Nat.add_le_add
    · rw [reverse,List.length_map]; exact tags p
    apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := R) ?_)
    · exact Nat.mul_le_mul_right _ (Nat.le_trans len sr)
    intro z
    rw [reverse,List.length_map]
    exact tags (t z.1)
  have wt : Siblings.mass S sel T M ≤ R :=
    Nat.le_trans (g sel M a l len sm).2 (mono (Nat.le_refl _) (by omega) (Nat.le_refl _))
  have small : UnaryPrune.SmallGraph (graph S sel T M) b U := by
    unfold graphSize at u
    refine ⟨Nat.le_trans a.states su,by omega,?_,Nat.le_trans v su⟩
    change 1+Siblings.mass S sel T M ≤ U
    omega
  have u := small.states
  have v := small.target
  have wt₂ := small.weight
  have cut : UnaryPrune.bound (graph S sel T M) b ≤ pathLimit U := by
    unfold UnaryPrune.bound cutoff pathLimit
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.le_trans l su))))
  have lim : UnaryPrune.Sized (basis S sel T b M) (coverSize U) :=
    UnaryPrune.sized_mono (UnaryPrune.early_size _ _ small)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ cut)))
  unfold budget; rw [iterate_add]
  exact UnaryPrune.sized_mono lim (Nat.le_trans (w U)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Inventory
