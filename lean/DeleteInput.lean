import SeparatedCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme Rows Trees Relations Restore LinearBVASS

def sliceSize (s : Nat) := s+mergeSize s (1+s+s+s*s)+1
def copySize (s : Nat) := s*(s+1)+1+s*((s+1)*(s+1)^s)+sliceSize s

theorem copy_elem : Elementary id copySize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold copySize sliceSize mergeSize; elem_nat

theorem slice_width {F : Form D (d+1)} (a : Width s F) (l : d+1 ≤ s) (j : Fin (d+1))
    {v : Int} (u : v.natAbs ≤ s+s+s*s) (dim : (F.body.coordinateSlice j v).BoundedDimension D) :
    Width (sliceSize s) (⟨F.body.coordinateSlice j v,dim⟩ : Form D d) := by
  let w := 1+s+s+s*s
  have h : Sized w (.equal (coordinateRow j) (-v)) := by
    refine ⟨show 1 ≤ w by unfold w; omega,?_,?_⟩
    · change (-v).natAbs ≤ w
      rw [Int.natAbs_neg]; unfold w; omega
    intro i
    change (coordinateRow j i).natAbs ≤ w
    unfold coordinateRow; split <;> simp [w] <;> omega
  have lim : s+mergeSize (d+1) w+1 ≤ sliceSize s := by
    unfold sliceSize mergeSize w; width_mono
  apply Width.up _ lim
  constructor
  · simp only [PathFormula.coordinateSlice,PathFormula.projectFree,PathFormula.restrict,List.length_map]
    exact Nat.le_trans a.count (Nat.pow_le_pow_right (by decide) (by omega))
  intro c m
  simp only [PathFormula.coordinateSlice,PathFormula.projectFree,PathFormula.restrict,List.mem_map] at m
  obtain ⟨_,⟨z,t,rfl⟩,rfl⟩ := m
  have g := a.clauses z t
  have k := Fits.up g (by omega : s ≤ s+mergeSize (d+1) w+1)
  exact ⟨k.graphs,k.count,k.arity,k.dim,(Fits.formula g).join (h.merge _)⟩

variable {T : Table D (d+1) q}

theorem copy_count (a : TableSize s T) (j : Fin (d+1)) (l : B ≤ s) :
    (projectRules j B (labelsOf T)).length ≤ s*((s+1)*(s+1)^s) := by
  have len : (labelsOf T).length ≤ s := by rw [labelsOf,List.length_map]; exact a.rows
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply flat_on
  intro r m
  obtain ⟨z,h,rfl⟩ := List.mem_map.mp m
  apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := (s+1)^s) ?_)
  · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ (Nat.succ_le_succ l)
  intro p
  rw [List.length_map]
  apply Nat.le_trans (word_count ..)
  rw [List.length_finRange]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ l) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (a.arity z h))

theorem copy_table (a : TableSize s T) (j : Fin (d+1)) (l : B ≤ s)
    (f : Fin q × Fin (B+1) → Fin m) (v : m ≤ s*(s+1)+1) :
    TableSize (copySize s) (Reindex.indexed (projectRules j B (labelsOf T))
      (projectRules_dim (dim T) j B) f) := by
  let U := Reindex.indexed (projectRules j B (labelsOf T)) (projectRules_dim (dim T) j B) f
  have row (z) (h : z ∈ U) : z.1.children.length ≤ s ∧
      (∀ i, (z.1.update i).natAbs ≤ s) ∧ Width (sliceSize s) z.2 := by
    obtain ⟨⟨r,m⟩,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨t,ht,g⟩ := List.mem_flatMap.mp m
    obtain ⟨p,_,g⟩ := List.mem_flatMap.mp g
    obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp g
    obtain ⟨t,mt,rfl⟩ := List.mem_map.mp ht
    have al := a.arity t mt
    refine ⟨?_,fun i => a.updates t mt (skipCoordinate j i),?_⟩
    · simp only [Arity.rename,projectRule,List.length_map,List.length_zip]
      exact Nat.le_trans (Nat.min_le_left ..) al
    have len : cs.length ≤ s := Nat.le_trans (Nat.le_of_eq ((wordsOfLength_correct ..).mp hcs).1) al
    have total : (cs.map Fin.val).sum ≤ s*s :=
      Nat.le_trans (PlaneRank.sum_map _ _ (fun i _ => Nat.le_trans (Nat.le_of_lt_succ i.isLt) l))
        (Nat.mul_le_mul_right _ len)
    apply slice_width (a.labels t mt) a.dim j
    have := a.updates t mt j
    dsimp only
    omega
  have big : s ≤ copySize s := by unfold copySize sliceSize; omega
  refine ⟨Nat.le_trans (Nat.le_of_succ_le a.dim) big,Nat.le_trans a.ambient big,?_,?_,?_,?_,?_⟩
  · unfold copySize; omega
  · rw [Reindex.indexed,List.length_map,List.length_attach]
    exact Nat.le_trans (copy_count a j l) (by unfold copySize; omega)
  · exact fun z m => Nat.le_trans (row z m).1 big
  · exact fun z m i => Nat.le_trans ((row z m).2.1 i) big
  exact fun z m => (row z m).2.2.up (by unfold copySize; omega)
end AckermannBVASS.Joint.Effective.Geometric
