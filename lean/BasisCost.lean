import EarlySize
import ChartRadius
namespace AckermannBVASS.Inventory
open Rows Siblings LinearBVASS Joint Joint.Effective.Geometric

def graphSize (s : Nat) := 1+s+s*s
def coverSize (s : Nat) := (s+2)^(pathLimit s+1)*s
def basisSize (s : Nat) := (s+coverSize s)*(s+coverSize s)

theorem basis_elem : Elementary id basisSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id pathLimit := by unfold pathLimit; elem_nat
  have z : Elementary id coverSize := by unfold coverSize; elem_nat
  unfold basisSize; elem_nat

theorem base_size {solve : Unary.Solver D d} {sel : Fin n → Fin d}
    {T : Table D d q} {b : Vec n} {M : List (Mark q n)}
    (h : UnaryPrune.SmallGraph (graph solve sel T M) b s) (l : n ≤ s)
    (len : M.length ≤ s) (sm : ∀ z ∈ M, norm z.2 ≤ s) :
    boxBase solve sel T b M ≤ basisSize s := by
  have u := h.states
  have v := h.target
  have w := h.weight
  have cut : UnaryPrune.bound (graph solve sel T M) b ≤ pathLimit s := by
    unfold UnaryPrune.bound cutoff pathLimit
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
      (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) l)))
  have a : UnaryPrune.Sized (basis solve sel T b M) (coverSize s) :=
    UnaryPrune.sized_mono (UnaryPrune.early_size _ _ h)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ cut)))
  have size : (M ++ basis solve sel T b M).length ≤ s+coverSize s := by
    rw [List.length_append]
    exact Nat.add_le_add len a.1
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ size)
  apply PlaneRank.sum_map
  intro z m
  rcases List.mem_append.mp m with p | p
  · exact Nat.le_trans (sm z p) (Nat.le_add_right ..)
  exact Nat.le_trans (a.2 z p) (Nat.le_add_left ..)

theorem basis_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (sel : Fin n → Fin d) (b : Vec n)
      (M : List (Mark q n)), TableSize s T → n ≤ s → norm b ≤ s → M.length ≤ s →
      (∀ z ∈ M, norm z.2 ≤ s) →
      boxBase (Family.solver paths) sel T b M ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := tag_size h
  obtain ⟨j,g⟩ := reverse_budget h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id graphSize := by unfold graphSize; elem_nat
  obtain ⟨k,c⟩ := y
  obtain ⟨r,w⟩ := basis_elem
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
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (base_size small (Nat.le_trans l su) (Nat.le_trans len su)
    (fun z m => Nat.le_trans (sm z m) su)) (Nat.le_trans (w U)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Inventory
