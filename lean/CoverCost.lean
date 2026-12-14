import PreparedSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Height

theorem witness_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d} {F : Form D d} {x : Vec d}, FormSize s F →
      witness (Family.solver solve) F = some x → norm x ≤ budget (max 2 D) k s := by
  obtain ⟨k,g⟩ := form_cost h
  refine ⟨k,?_⟩
  intro s d F x a b
  obtain ⟨c,m,rfl⟩ := Option.map_eq_some_iff.mp b
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? m)
  exact ((g F a).2 v t).2.1

theorem cover_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T →
      ∀ (p : Fin q) (b : Vec d), norm b ≤ s →
      Good (budget (max 2 D) k s)
        (Family.formula solve (above (roots T (Height.bound T b) p) b)) := by
  obtain ⟨i,f⟩ := cover_input
  obtain ⟨j,g⟩ := form_cost h
  refine ⟨i+j,?_⟩
  intro s d q T a p b l
  apply (g _ (f a p b l)).up
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))

theorem roots_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T →
      ∀ {H}, H ≤ s → ∀ (p : Fin q),
      Good (budget (max 2 D) k s) (Family.formula solve (roots T H p)) := by
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power max_width
  obtain ⟨j,g⟩ := form_cost h
  refine ⟨i+j,?_⟩
  intro s d q T a H l p
  apply (g _ (roots_size a l p).size).up
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
end AckermannBVASS.Joint.Effective.Geometric
