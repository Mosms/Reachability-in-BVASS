import LabelWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LabelWord LinearBVASS Scheme Invariant Relations
variable {T : Table D d q} {L : Word D d q} {H : Fin m → Effect d}

def sumSize (s : Nat) := s*2+1+(s*(1+s)+1)
def deeperSize (s : Nat) := s*2+1+s*(s*s)+1
def filterSize (s : Nat) := s+1+s*wordUnit s+(s+(s+(s+s))+1)+1+
  mergeSize (s*s+(s+(s+s))) (sumSize s+(patchSize s+deeperSize s+1)+1)+1

theorem filter_elem : Elementary id filterSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold filterSize wordUnit letterWidth mergeSize sumSize patchSize deeperSize; elem_nat

theorem tally_size (ht : TableSize s T) (sub : L ⊆ T) (l : L.length ≤ s) (m : Nat) :
    Sized (sumSize s) (tally m L) := by
  have := ht.dim
  have := Nat.mul_le_mul_right (1+s) l
  refine ⟨Nat.le_trans (zeros_nodes _) (by unfold sumSize; omega),?_⟩
  unfold tally zeros
  apply allOk
  intro j _
  exact ((DualBasis.lift_size (term_sum ht sub j)).addTerms (coord_term _).neg).up
    (by unfold sumSize; omega)

theorem deeper_size {b : Vec d} (ds : d ≤ s) (rows : DualSize s H) (bs : norm b ≤ s) :
    Sized (deeperSize s) (deeper H b) := by
  constructor
  · apply Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
    have := rows.len
    unfold deeperSize; omega
  apply allOk
  intro g mem
  constructor
  · have l := Nat.le_trans (Inventory.dot_size (rows.row g mem) (x := intVec b) (t := s)
      (fun j => by simpa [intVec] using Nat.le_trans (norm_covers b j) bs))
      (Nat.mul_le_mul_right _ ds)
    change (Eliminate.dot g.val (intVec b)+1).natAbs ≤ _
    unfold deeperSize; omega
  intro i
  change (-g.val i).natAbs ≤ _
  rw [Int.natAbs_neg]
  exact Nat.le_trans (rows.row _ mem _) (by unfold deeperSize; omega)

theorem filter_width (ht : TableSize s T) (sub : L ⊆ T) (l : L.length ≤ s)
    {a : Effect d} {b : Vec d} (ms : m ≤ s) (mag : ∀ i j, (H i j).natAbs ≤ s)
    (am : ∀ i, (a i).natAbs ≤ s) (rows : DualSize s H) (bs : norm b ≤ s) :
    Width (filterSize s) (LabelWord.filter H a b L) := by
  have ds := ht.dim
  have amb := ht.ambient
  have f := (equations_size ds ms mag am).join ((deeper_size ds rows bs).rename
    (f := Fin.castAdd (m+m)) (fun _ _ e => Fin.ext (congrArg (@Fin.val (d+(m+m))) e)))
  have j := (tally_size ht sub l m).join (f.rename (f := Fin.natAdd (width L))
    (fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg (@Fin.val (width L+(d+(m+m)))) e))))
  apply Width.up ((labels_size ht sub l).join (trivial_size D _) j _)
  rw [word_length]
  unfold filterSize mergeSize; width_mono

theorem filter_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m} {T : Table D d q} {H : Fin m → Effect d} {a : Effect d}
      {b : Vec d} {L : Word D d q}, TableSize s T → L ⊆ T → L.length ≤ s →
      m ≤ s → (∀ i j, (H i j).natAbs ≤ s) → (∀ i, (a i).natAbs ≤ s) →
      DualSize s H → norm b ≤ s →
      Good (budget (max 2 D) k s) (Family.formula paths (LabelWord.filter H a b L)) := by
  obtain ⟨i,f⟩ := form_cost h
  obtain ⟨j,g⟩ := (LinearBVASS.fixed 2).power filter_elem
  refine ⟨j+i,?_⟩
  intro s d q m T H a b L ht sub len ms mag am rows bs
  exact (f _ (filter_width ht sub len ms mag am rows bs).size).up
    (subsequent _ (Nat.le_trans (g s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
end AckermannBVASS.Joint.Effective.Geometric
