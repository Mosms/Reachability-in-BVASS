import CappedCost
namespace AckermannBVASS.SideLayers
open Rows Rank Residue Dimension Relations LinearBVASS Joint.Effective.Geometric

variable {T : Table D d q} {p : Fin q}

theorem pair_size {solve : Unary.Solver D d} (s : side T p)
    (l : Siblings.tagBound solve (twins T p) R) (j : Fin d) :
    ((pickPair solve s).val.2.2 j).natAbs ≤ R := by
  unfold pickPair
  dsimp only
  split
  · rename_i e _
    obtain ⟨t,m,v⟩ := List.any_eq_true.mp ((Active.test_spec solve T p).mpr s)
    have a : t ∈ (twins T p).filter (fun t => (Height.witness solve t.label).isSome) := List.mem_filter.mpr ⟨m,v⟩
    rw [e] at a; contradiction
  rename_i t ts _ _ e _
  have mem := List.mem_filter.mp (show t ∈ (twins T p).filter
    (fun t => (Height.witness solve t.label).isSome) by rw [e]; simp)
  split
  · rename_i g
    have h := mem.2
    rw [g] at h; contradiction
  rename_i y g
  obtain ⟨c,h,eq⟩ := Option.map_eq_some_iff.mp g
  change (t.edge.update j + (y j : Int)).natAbs ≤ R
  rw [← eq]
  exact l ⟨t,c⟩ (List.mem_flatMap.mpr
    ⟨t,mem.1,List.mem_map.mpr ⟨c,List.mem_of_mem_head? h,rfl⟩⟩) j

theorem high_size {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {p : Fin q} (cof : Cofinal (system T) p)
      (b : Vec d), TableSize s T → norm b ≤ s →
      norm (high (Family.solver paths) cof b).val ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := cover_input
  obtain ⟨j,z⟩ := witness_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,g⟩ := x.plus x
  refine ⟨i+j+k,?_⟩
  intro s d q T p cof b a nb
  unfold high
  dsimp only
  split
  · rename_i e
    have hit := (Height.cover_spec (Family.solver paths) T p b).mpr (cof b)
    unfold Height.cover at hit
    rw [e] at hit; contradiction
  rename_i y e
  let B := budget (max 2 D) (i+j) s
  have u : norm y ≤ B := by
    unfold B budget; rw [iterate_add]
    exact Nat.le_trans (z (f a p b nb) e)
      (LinearBVASS.mono (Nat.le_refl _) (Nat.le_refl _)
        (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  apply Joint.norm_upper
  intro r
  have l : b r ≤ B := Nat.le_trans (norm_covers b r) (Nat.le_trans nb (LinearBVASS.grow ..))
  apply Nat.le_trans (Nat.add_le_add l (Nat.le_trans (norm_covers y r) u))
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (g B) (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))

theorem pump_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {p : Fin q} (strong : Strong T)
      (v : side T p) (cof : Cofinal (system T) p), TableSize s T →
      norm (pump (Family.solver paths) strong v cof).c ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := tag_size h
  obtain ⟨j,u⟩ := Inventory.route_cost h
  obtain ⟨k,g⟩ := high_size h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,y⟩ := (x.plus x).plus (LinearBVASS.fixed 1)
  obtain ⟨r,w⟩ := (x.plus x).plus x
  refine ⟨i+j+l+k+r,?_⟩
  intro s d q T p strong v cof a
  let solve := Family.solver (d := d) paths
  let t := pickPair solve v
  let route := Restrict.route solve (strong t.val.2.1 p)
  let b := fun j => (t.val.2.2 j).natAbs + wordMagnitude route.val + 1
  let big := large_at cof (Restrict.route solve (strong p t.val.1)).property
  let z := (high solve big b).val
  let B := budget (max 2 D) (i+j) s
  let C := budget (max 2 D) l B
  let U := budget (max 2 D) k C
  have tb (j) : (t.val.2.2 j).natAbs ≤ B :=
    Nat.le_trans (pair_size v (f ((table_rows a).2 p)).1 j)
      (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have rb : wordMagnitude route.val ≤ B := Nat.le_trans (u a (strong t.val.2.1 p))
    (LinearBVASS.mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
  have bc : B+B+1 ≤ C := Nat.le_trans (y B)
    (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sb : s ≤ B := LinearBVASS.grow ..
  have cu : C ≤ U := LinearBVASS.grow ..
  have bu : norm b ≤ C := Joint.norm_upper _ (fun j =>
    Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add (tb j) rb)) bc)
  have zu : norm z ≤ U := g big b (a.up (by omega)) bu
  have final : U+U+U ≤ budget (max 2 D) (i+j+l+k+r) s := by
    unfold budget; rw [iterate_add,iterate_add,iterate_add]
    exact Nat.le_trans (w U) (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  apply Joint.norm_upper
  intro m
  change (t.val.2.2 m + (z m : Int) + wordEffect route.val m).toNat ≤ _
  have := tb m
  have := wordEffect_abs_le route.val m
  have := norm_covers z m
  omega
end AckermannBVASS.SideLayers
