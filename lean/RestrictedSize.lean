import RestrictedRange
namespace AckermannBVASS.Inventory
open Rows Restrict LinearBVASS Joint.Effective.Geometric Scheme Relations

def restrictionWidth (s : Nat) :=
  s+(s+0+1)+1+mergeSize (s+0) (1+s+2*s+s*(s*s)+s*s)+1
def tagCount (s : Nat) := s*(2*s+1)
def restrictionSize (s : Nat) :=
  s+2+tagCount s+3*(tagCount s+1)^2*(tagCount s*s)+restrictionWidth s

theorem restriction_elem : Elementary id restrictionSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold restrictionSize tagCount restrictionWidth mergeSize; elem_nat

theorem tag_count (l : q ≤ s) (u : B ≤ s) : (Restrict.tags q B).length ≤ tagCount s := by
  apply Nat.le_trans (Joint.PlaneRank.flat_bound _ _ (n := 2*B+1) ?_)
  · rw [List.length_finRange]; unfold tagCount; width_mono
  intro i; simp

theorem tag_value (u : B ≤ s) (i : Fin (Restrict.tags q B).length) :
    (value q B i).natAbs ≤ s := by
  have m : key q B i ∈ Restrict.tags q B := List.get_mem ..
  obtain ⟨p,_,z⟩ := List.mem_flatMap.mp m
  obtain ⟨j,h,e⟩ := List.mem_map.mp z
  have := List.mem_range.mp h
  unfold value; rw [← e]; dsimp; omega

theorem total_size {v : Fin m → Int} (h : ∀ i, (v i).natAbs ≤ s)
    (L : List (Fin m)) : (Restrict.total v L).natAbs ≤ L.length*s := by
  induction L with
  | nil => simp [Restrict.total]
  | cons i L ih =>
    unfold Restrict.total
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (h i) ih)

theorem cut_width {F : Form D d} (a : Width s F) (l : d ≤ s) (u : D ≤ s)
    {h : Effect d} (b : ∀ i, (h i).natAbs ≤ s)
    {z : Int} (g : z.natAbs ≤ s+2*s+s*(s*s)) :
    Width (restrictionWidth s) (Restrict.cut h z F) := by
  have t : Sized (1+s+2*s+s*(s*s)+s*s) (.equal (renameRow d h (Fin.castAdd 0)) (-z)) := by
    refine ⟨show 1 ≤ _ by omega,?_,?_⟩
    · change (-z).natAbs ≤ _
      rw [Int.natAbs_neg]; omega
    intro i
    exact Nat.le_trans (Small.rename_bound h _ b i)
      (Nat.le_trans (Nat.mul_le_mul_right _ l) (Nat.le_add_left ..))
  unfold Restrict.cut
  apply (a.join (trivial_size D 0) t _).up
  unfold restrictionWidth mergeSize; width_mono

theorem restriction_table {T : Table D d q} (a : TableSize s T)
    {h : Effect d} (b : ∀ i, (h i).natAbs ≤ s) (u : B ≤ s) :
    TableSize (restrictionSize s) (restrictTable T h B) := by
  have sz := tag_count a.states u
  have lim := Nat.le_trans (choices_count _)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.succ_le_succ sz) 2))
  have row (z) (mem : z ∈ restrictTable T h B) :
      z.1.children.length ≤ 2 ∧ (∀ j, (z.1.update j).natAbs ≤ s) ∧ Width (restrictionWidth s) z.2 := by
    obtain ⟨L,m,g⟩ := List.mem_flatMap.mp mem
    obtain ⟨r,_,g⟩ := List.mem_flatMap.mp g
    obtain ⟨t,p,rfl⟩ := List.mem_map.mp g
    have len := (Store.choices_spec L).mp m
    have mt := (List.mem_filter.mp p).1
    refine ⟨len,a.updates t mt,cut_width (a.labels t mt) a.dim a.ambient b ?_⟩
    have x := tag_value u r
    have y := Nat.le_trans (total_size (tag_value u) L) (Nat.mul_le_mul_right _ len)
    have w := Nat.le_trans (dot_size b (a.updates t mt)) (Nat.mul_le_mul_right _ a.dim)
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
  rw [localRows,List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) a.rows
end AckermannBVASS.Inventory
