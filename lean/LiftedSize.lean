import ReverseSize
import InventoryPlan

namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Trees Inventory

def extendedSize (s : Nat) := s*(s*(s+s))+s*(s*(s*(s+s)))+
  (s+(s+actionCost s s 0)+postCost s)

structure RowSize (s : Nat) (L : Unary.Input D d q) : Prop where
  count : L.length ≤ s
  update : ∀ t ∈ L, ∀ j, (t.edge.update j).natAbs ≤ s
  label : ∀ t ∈ L, Width s t.label

theorem extended_size {T : Table D d q} (h : TableSize s T) {F : Sets D d q}
    (u : ∀ p, Width s (F p)) :
    RowSize (extendedSize s) (extendRows T id F) := by
  obtain ⟨a,b⟩ := table_rows h
  have l : s ≤ extendedSize s := by unfold extendedSize; omega
  constructor
  · rw [extendRows,List.length_append]
    apply Nat.le_trans _ (Nat.le_add_right ..)
    apply Nat.add_le_add a.len
    have le : (List.finRange q).length ≤ s := by rw [List.length_finRange]; exact h.states
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ le)
    apply PlaneRank.flat_bound
    intro i
    rw [List.length_map]; exact (b _).len
  · intro t m j
    rcases List.mem_append.mp m with e | e
    · exact Nat.le_trans (a.update _ e _) l
    obtain ⟨i,_,r⟩ := List.mem_flatMap.mp e
    obtain ⟨v,w,rfl⟩ := List.mem_map.mp r
    exact Nat.le_trans ((b _).update _ w _) l
  intro t m
  rcases List.mem_append.mp m with e | e
  · exact (a.label _ e).up l
  obtain ⟨i,_,r⟩ := List.mem_flatMap.mp e
  obtain ⟨v,w,rfl⟩ := List.mem_map.mp r
  apply (((b _).label _ w).post ((u i).action (a := fun _ => 0)
    (s := 0) (fun _ => Nat.le_refl _))).up
  apply Nat.le_trans _ (Nat.le_add_left ..)
  have := h.dim
  have := h.ambient
  unfold actionCost postCost mergeSize; width_mono

theorem lifted_cost : ∃ k, ∀ {s D d q} {T : Table D d q}, TableSize s T →
    RowSize (budget 2 k s) (lifted T (height T)) := by
  obtain ⟨i,f⟩ := bounded_size
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id extendedSize := by unfold extendedSize actionCost postCost mergeSize; elem_nat
  obtain ⟨j,g⟩ := y
  refine ⟨i+j,?_⟩
  intro s D d q T h
  have v := extended_size (h.up (grow 2 i s)) (f h)
  have l : extendedSize (budget 2 i s) ≤ budget 2 (i+j) s := by
    unfold budget; rw [iterate_add]; exact g _
  exact ⟨Nat.le_trans v.count l,fun _ m r => Nat.le_trans (v.update _ m r) l,
    fun _ m => (v.label _ m).up l⟩

theorem tag_fits_up {t : Inventory.Tag D d q} (h : TagFits s t) (l : s ≤ b) : TagFits b t :=
  ⟨fun i => Nat.le_trans (h.1 i) l,h.2.1.up l,h.2.2.up l⟩

theorem inventory_tags {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T →
      let R := budget (max 2 D) k s
      (tags T paths).length ≤ R ∧ ∀ t ∈ tags T paths, TagFits R t := by
  obtain ⟨i,f⟩ := lifted_cost
  obtain ⟨j,g⟩ := form_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,u⟩ := (LinearBVASS.fixed 2).power x
  obtain ⟨r,b⟩ := x.plus (x.times x)
  refine ⟨i+k+j+r,?_⟩
  intro s d q T a
  let B := budget 2 i s
  let C := budget (max 2 D) (i+k+j) s
  have l : B ≤ C := mono (Nat.le_max_left ..) (by omega) (Nat.le_refl _)
  have m : C+C*C ≤ budget (max 2 D) (i+k+j+r) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b C) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have v := f a
  have w (t) (p : t ∈ lifted T (height T)) : Good C (Family.formula paths t.label) := by
    apply (g _ (v.label _ p).size).up
    have e : 2^B ≤ budget 2 (i+k) s := by
      unfold budget; rw [iterate_add]; exact u B
    unfold C budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans e
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  constructor
  · apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_left ..) m)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans v.count l))
    apply flat_on
    intro t p
    rw [List.length_map]; exact (w t p).1
  intro t p
  obtain ⟨y,q,z⟩ := List.mem_flatMap.mp p
  obtain ⟨c,e,rfl⟩ := List.mem_map.mp z
  apply tag_fits_up _ (Nat.le_trans (Nat.le_add_right ..) m)
  exact ⟨fun i => Nat.le_trans (v.update _ q i) l,(v.label _ q).up l,(w _ q).2 c e⟩
end AckermannBVASS.Joint.Effective.Geometric
