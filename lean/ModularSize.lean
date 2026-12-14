import RankOnePump
namespace AckermannBVASS.Inventory
open Rows Restrict LinearBVASS Joint.Effective.Geometric Scheme Relations
theorem modular_cut (lim : M ≤ s) {F : Form D d} (a : Width s F) (l : d ≤ s) (u : D ≤ s)
    {h : Effect d} (b : ∀ i, (h i).natAbs ≤ s)
    {z : Int} (g : z.natAbs ≤ s+2*s+s*(s*s)) :
    Width (restrictionWidth s) (Modular.cut M h z F) := by
  have t : Sized (1+s+2*s+s*(s*s)+s*s) (.congruent (renameRow d h (Fin.castAdd 0)) (-z) M) := by
    refine ⟨show 1 ≤ _ by omega,⟨?_,?_⟩,by omega⟩
    · change (-z).natAbs ≤ _
      rw [Int.natAbs_neg]; omega
    intro i
    exact Nat.le_trans (Small.rename_bound h _ b i)
      (Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_left ..))
  unfold Modular.cut
  apply (a.join (trivial_size D 0) t _).up
  unfold restrictionWidth mergeSize; width_mono

theorem modular_table {T : Table D d q} (a : TableSize s T)
    (i : Fin d) (p : Fin q) (pos : 0 < M) (u : M ≤ s) :
    TableSize (restrictionSize s) (Modular.tagged M T i p pos) := by
  let h := unitCoeff i 1
  have one : 1 ≤ s := by omega
  have b (j) : (h j).natAbs ≤ s := by unfold h unitCoeff; split <;> simp [one]
  have sz : (Modular.index q M).length+1 ≤ tagCount s := by
    have count : (Modular.index q M).length ≤ q*M := by
      apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (n := M) ?_)
      · simp
      intro x; simp
    have le := Nat.mul_le_mul a.states u
    unfold tagCount
    rw [Nat.mul_succ,Nat.mul_comm 2 s,← Nat.mul_assoc]
    omega
  let v := fun j => ((Modular.read M p pos j).2.val : Int)
  have small (j) : (v j).natAbs ≤ s := by
    unfold v; rw [Int.natAbs_natCast]
    exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) u
  have lim := Nat.le_trans (choices_count _)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.succ_le_succ sz) 2))
  have row (z) (mem : z ∈ Modular.tagged M T i p pos) :
      z.1.children.length ≤ 2 ∧ (∀ j, (z.1.update j).natAbs ≤ s) ∧ Width (restrictionWidth s) z.2 := by
    obtain ⟨L,m,g⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,_,g⟩ := List.mem_flatMap.mp g
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp g
    have len := (Store.choices_spec L).mp m
    have mt := (List.mem_filter.mp p).1
    refine ⟨len,a.updates t mt,modular_cut u (a.labels t mt) a.dim a.ambient b ?_⟩
    have x := small r
    have y := Nat.le_trans (total_size small L) (Nat.mul_le_mul_right _ len)
    have w := Nat.le_trans (dot_size b (a.updates t mt)) (Nat.mul_le_mul_right _ a.dim)
    change (v r - Restrict.total v L - Eliminate.dot h t.1.update).natAbs ≤ _
    omega
  have big : s ≤ restrictionSize s := by unfold restrictionSize; omega
  refine ⟨Nat.le_trans a.dim big,Nat.le_trans a.ambient big,by unfold restrictionSize; omega,
    ?_,fun z m => Nat.le_trans (row z m).1 (by unfold restrictionSize; omega),
    fun z m i => Nat.le_trans ((row z m).2.1 i) big,
    fun z m => (row z m).2.2.up (by unfold restrictionSize; omega)⟩
  apply Nat.le_trans _ (show 3*(tagCount s+1)^2*(tagCount s*s) ≤ restrictionSize s by
    unfold restrictionSize; omega)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ lim)
  apply Joint.PlaneRank.flat_bound
  intro L
  apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (n := s) ?_)
  · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ sz
  intro i
  rw [Modular.localRows,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) a.rows
end AckermannBVASS.Inventory
