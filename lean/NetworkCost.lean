import InteriorStep
namespace AckermannBVASS.Inventory
open Rows Dimension Restrict Residue LinearBVASS Joint.Effective.Geometric

theorem route_valid {T : Table D d q} (solve : Unary.Solver D d) {p r : Fin q}
    (e : ∃ u, EffectWalk (Tail.edge T) p r u) :
    (route solve e).val ∈ connect solve T p r (depth T) := by
  unfold route
  split
  · rename_i h
    obtain ⟨w,m⟩ := availableRoute solve e
    rw [h] at m; contradiction
  · rename_i w tail h
    change w ∈ connect solve T p r (depth T)
    rw [h]; exact List.mem_cons_self

theorem seed_valid {T : Table D d q} (solve : Unary.Solver D d) {p : Fin q}
    (e : Cofinal (system T) p) :
    Height.witness solve (Store.bounded T p) = some (Dimension.seed solve e).val := by
  simp only [Dimension.seed]
  split
  · rename_i h
    obtain ⟨x,r,_⟩ := e (zero d)
    have t := (Height.witness_spec solve (Store.bounded T p)).mpr (Store.productive solve r)
    rw [h] at t; contradiction
  · assumption

theorem network_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m} {T : Table D d q} {H : Fin m → Effect d}
      (g : Strong T) (o : Fin q) (b : side T o) (e : Cofinal (system T) o)
      (gen : Dimension.Generated T H), TableSize s T →
      let N := network (Family.solver paths) g o b e gen
      ∀ p j, (N.base p j).natAbs ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := Pump.net_bound h
  obtain ⟨j,z⟩ := roots_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,v⟩ := x.plus max_height
  obtain ⟨l,w⟩ := x.plus x
  refine ⟨k+(i+j)+l,?_⟩
  intro s d q m T H g o b e gen a N p y
  let B := budget (max 2 D) k s
  let R := budget (max 2 D) (i+j) B
  have sb : s ≤ B := LinearBVASS.grow ..
  have ht : Height.bound T (zero d) ≤ B :=
    Nat.le_trans (bound_size a _ (Joint.norm_upper _ (fun _ => Nat.zero_le _)))
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (v s)
        (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  have l₁ : norm N.root ≤ R := by
    obtain ⟨c,m,rfl'⟩ := Option.map_eq_some_iff.mp (seed_valid (Family.solver paths) e)
    change norm (Dimension.seed (Family.solver paths) e).val ≤ R
    rw [← rfl']
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? m)
    exact Nat.le_trans ((z (a.up sb) ht o).2 v t).2.1
      (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
  have l₂ : wordMagnitude (N.paths p) ≤ R := by
    obtain ⟨len,path⟩ := (connect_spec ..).mp (route_valid (Family.solver paths) (g o p))
    have u : depth T ≤ B := Nat.max_le.mpr ⟨Nat.le_trans a.states sb,ht⟩
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (f (a.up sb) u len path).2
      (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)))
  suffices lim : R+R ≤ budget (max 2 D) (k+(i+j)+l) s by
    apply Nat.le_trans (Int.natAbs_add_le ..)
    exact Nat.le_trans (Nat.add_le_add (by simpa [intVec] using Nat.le_trans (norm_covers N.root y) l₁)
      (Nat.le_trans (wordEffect_abs_le _ y) l₂)) lim
  unfold budget; rw [iterate_add,iterate_add]
  exact Nat.le_trans (w R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Inventory
