import FibreCost
import LoopGrowth
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Trees Siblings

theorem first_lift (solve : Unary.Solver D d) {T : Table D d q} {sel : Fin n → Fin d}
    (h : projection sel T p z)
    (small : ∃ x, Height.small (system T) H p x ∧ project sel x = z) :
    ∃ i ≤ H, Height.witness solve (fibre sel (Height.roots T i p) z) =
      some (representative solve h).val := by
  obtain ⟨x,v,e⟩ := small
  obtain ⟨y,m⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec solve
    (fibre sel (Height.roots T H p) z)).mpr ⟨x,(fibre_spec ..).mpr
      ⟨(Height.roots_spec ..).mpr v,e⟩⟩)
  exact find_first (fun i => Height.witness solve (fibre sel (Height.roots T i p) z))
    ⟨H,Option.isSome_iff_exists.mpr ⟨y,m⟩⟩ 0 (by simp) m

theorem representative_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q n} {T : Table D d q} {sel : Fin n → Fin d} {p z},
      TableSize s T → n ≤ s → norm z ≤ s → ∀ r : projection sel T p z,
      (∃ x, Height.small (system T) s p x ∧ project sel x = z) →
      norm (representative (Family.solver solve) r).val ≤ budget (max 2 D) k s := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power
    (fibre_elem.compose (p := fun s => s+maxWidth s) (x.plus max_width))
  obtain ⟨j,g⟩ := witness_cost h
  refine ⟨i+j,?_⟩
  intro s d q n T sel p z a l u r b
  obtain ⟨k,t,w⟩ := first_lift (Family.solver solve) r b
  have le := Nat.le_add_right s (maxWidth s)
  have m := fibre_size sel (Nat.le_trans a.ambient le) (Nat.le_trans a.dim le) (Nat.le_trans l le)
    ((roots_size a t p).up (Nat.le_add_left ..)) z (Nat.le_trans u le)
  apply Nat.le_trans (g m.size w)
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))

theorem saved_table {T : Table D d q} {C : List (Mark q d)} (h : TableSize s T)
    (l : C.length ≤ s) (v : ∀ u ∈ C, norm u.2 ≤ s) :
    TableSize (s+s*2+1+s) (withLeaves T C) := by
  have u := h.dim
  have a := h.ambient
  refine ⟨by omega,by omega,Nat.le_trans h.states (by omega),?_,?_,?_,?_⟩
  · rw [withLeaves,List.length_append,List.length_map]; have := h.rows; omega
  · intro t m
    rcases List.mem_append.mp m with e | e
    · exact Nat.le_trans (h.arity _ e) (by omega)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
    exact Nat.zero_le _
  · intro t m i
    rcases List.mem_append.mp m with e | e
    · exact Nat.le_trans (h.updates _ e i) (by omega)
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp e
    exact Nat.zero_le _
  intro t m
  rcases List.mem_append.mp m with e | e
  · exact (h.labels _ e).up (by omega)
  obtain ⟨z,t,rfl⟩ := List.mem_map.mp e
  exact (point_size z.2 (v z t)).up (by omega)

theorem retrieve_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q n} {T : Table D d q} {sel : Fin n → Fin d} {b} (out : Output sel T b),
      TableSize s T → n ≤ s → out.entries.length ≤ s → (∀ u ∈ out.entries, norm u.2 ≤ s) →
      BoundedLifts sel (withLeaves T out.entries) out.marks s →
      ∀ u ∈ out.lifts (Family.solver solve), norm u.2 ≤ budget (max 2 D) k s := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s : Nat => s+s*2+1+s) := by elem_nat
  obtain ⟨i,f⟩ := y
  obtain ⟨j,g⟩ := representative_cost h
  refine ⟨i+j,?_⟩
  intro s d q n T sel b out a l len v bound u m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  change norm (out.retrieve (Family.solver solve) z).val ≤ _
  rw [Output.retrieve]
  split
  · rename_i w e
    exact Nat.le_trans (v w (cache_hit e).1) (LinearBVASS.grow ..)
  obtain ⟨t,r,tv,eq⟩ := bound _ (List.mem_filter.mp z.property).1
  have le : s ≤ s+s*2+1+s := by omega
  have nm : norm z.val.2 ≤ s := by rw [← eq]; exact Nat.le_trans (norm_proj t sel) tv
  have p : projection sel (withLeaves T out.entries) z.val.1 z.val.2 := by
    obtain ⟨w,rw,vw,_⟩ := r
    exact ⟨t,⟨w,rw,vw⟩,eq⟩
  apply Nat.le_trans (g (saved_table a len v) (Nat.le_trans l le) (Nat.le_trans nm le)
    p ⟨t,Inventory.small_up r le,eq⟩)
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Joint.Effective.Geometric
