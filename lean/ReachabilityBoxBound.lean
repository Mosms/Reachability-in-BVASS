import BoxArity
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open Arity Encoding

theorem reach_mem_of_box_closed (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ l, ∀ {s q B} {T : Table D D q}, Binary (system T) → TableSize s T → bvassTime D l s ≤ B →
      ∀ {P}, ClosedAt B T P → ∀ p x, norm x ≤ s → Reach (system T) p x → P p x := by
  obtain ⟨a,f⟩ := (rank_solver_box_safety hd ok (d := D) (r := D) (Nat.le_refl _) (by omega)
    (Nat.le_refl _)).2 rfl hd
  obtain ⟨b,g⟩ := shield_cost hd
  obtain ⟨c,v⟩ := root_formula_cut_iff_reach hd ok
  refine ⟨a+b+c,?_⟩
  intro s q B T bin ht big P cl p x sz h
  have up (i) (m : i ≤ a+b+c) : bvassTime D i s ≤ B :=
    Nat.le_trans (F_arg_mono _ (mono (Nat.le_refl _) m (Nat.le_refl s))) big
  have l : s ≤ bvassTime D a s := by simpa [budget] using elementary_budget_le_bvass_time hd s 0 a
  have sh := g (Nat.le_trans ht.ambient l) (Nat.le_trans (padding_absorbed_by_bvass_time hd a b s) (up _ (by omega)))
  have eq : F (D+(D-2)+1) (budget (D+(D-2)) a s) = bvassTime D a s := by
    unfold bvassTime
    rw [show D+(D-2) = 2*D-2 by omega,show 2*D-2+1 = 2*D-1 by omega]
  exact f (s := s) (B := B) (by rw [eq]; exact sh) T bin (Dimension.ambient T) ht cl p x
    (((v bin ht p x sz).mpr h).up (up c (by omega)) (up c (by omega)))

theorem exists_box_limit (hd : 2 ≤ D) : ∃ k, BoxLimit D D k := by
  obtain ⟨k,ok⟩ := scale_exists hd
  obtain ⟨i,g⟩ := decoded_table
  obtain ⟨j,f⟩ := reach_mem_of_box_closed hd ok
  refine ⟨i+j,?_⟩
  intro w r e h hit
  subst D
  obtain ⟨S,p,x,t,u,m⟩ := hit
  obtain ⟨a,b⟩ := g S p x e t u
  let B := bvassTime r.2.1 (i+j) w.length * 2^w.length
  have lev : bvassTime r.2.1 j (budget 2 i w.length) ≤ B := by
    apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide)))
    apply F_arg_mono
    unfold budget; rw [iterate_add _ i j]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
  apply (box_read t u).mpr
  have z := f (prepare_binary _ _ _) a lev (box_prepare S p B r.1) _ x b ((prepare_iff ..).mpr m)
  rw [read_num _ (L := support (splitRules S) (.inl p)) List.mem_cons_self] at z
  exact z

theorem bvass_reachability_with_iterated_padding (d : Nat) (hd : 2 ≤ d) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := by
  obtain ⟨k,lim⟩ := exists_box_limit hd
  exact reachability_bound_of_box_limit hd lim

theorem fixed_dimension_reachability_bound : LinearBVASS.FixedDimensionReachabilityBound := bvass_reachability_with_iterated_padding

end AckermannBVASS.ClockTM
