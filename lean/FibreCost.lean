import CoverCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Trees Siblings

def fibreWidth (s : Nat) := s+(s+s*2+1+s)+1+mergeSize (s+s) (s*2+2)+1

theorem fibre_size (sel : Fin n → Fin d) (a : D ≤ s) (l : d ≤ s) (r : n ≤ s)
    {F : Form D d} (h : Width s F) (z : Vec n) (u : norm z ≤ s) :
    Width (fibreWidth s) (fibre sel F z) := by
  apply (h.join (point_size z u) (vector_size _ _) _).up
  unfold fibreWidth mergeSize; width_mono

theorem fibre_elem : Elementary id fibreWidth := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold fibreWidth mergeSize; elem_nat

theorem lifts_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q n H} (sel : Fin n → Fin d) {F : Sets D d q},
      D ≤ s → d ≤ s → n ≤ s → H ≤ s → (∀ p, Width s (F p)) →
      ∀ u ∈ lifts sel H F (Family.solver solve), norm u.2 ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power fibre_elem
  obtain ⟨j,g⟩ := witness_cost h
  refine ⟨i+j,?_⟩
  intro s d q n H sel F a b c l w u m
  obtain ⟨z,t,e⟩ := List.mem_filterMap.mp m
  obtain ⟨x,v,rfl⟩ := Option.map_eq_some_iff.mp e
  have y := fibre_size sel a b c (w z.1) z.2 (norm_upper _ (fun j =>
    Nat.le_trans ((box_mem _).mp t j) l))
  apply Nat.le_trans (g y.size v)
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))

theorem bounded_size : ∃ k, ∀ {s D d q} {T : Table D d q}, TableSize s T →
    ∀ p, Width (budget 2 k s) (Store.bounded T p) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,g⟩ := max_width.compose (p := fun s => s+maxHeight s) (x.plus max_height)
  refine ⟨k,?_⟩
  intro s D d q T h p
  have l := bound_size h (zero d) (norm_upper _ (fun _ => Nat.zero_le _))
  exact (roots_size (h.up (Nat.le_add_right s (maxHeight s)))
    (Nat.le_trans l (Nat.le_add_left ..)) p).up (g s)

theorem empty_entries {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T →
      ∀ (sel : Fin 0 → Fin d) (b : Vec 0),
      ∀ u ∈ (Siblings.empty (Family.solver solve) sel T b).entries,
        norm u.2 ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := bounded_size
  obtain ⟨j,g⟩ := lifts_cost h
  refine ⟨i+j,?_⟩
  intro s d q T a sel b u m
  apply Nat.le_trans (g sel (Nat.le_trans a.ambient (grow ..)) (Nat.le_trans a.dim (grow ..))
    (Nat.zero_le _) (Nat.zero_le _) (f a) u m)
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
