import SeparatorCost
namespace AckermannBVASS.Inventory
open Rows Restrict LinearBVASS Joint.Effective.Geometric

theorem dot_size {h x : Effect d} (a : ∀ j, (h j).natAbs ≤ s) (b : ∀ j, (x j).natAbs ≤ t) :
    (Eliminate.dot h x).natAbs ≤ d*(s*t) :=
  weighted_abs (H := fun i => fun _ : Fin 1 => x i) (fun i _ => b i) a 0

theorem route_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {p r : Fin q}, TableSize s T →
      ∀ e : ∃ u, EffectWalk (Tail.edge T) p r u,
      wordMagnitude (route (Family.solver paths) e).val ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := Pump.net_bound h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,v⟩ := x.plus max_height
  refine ⟨k+i,?_⟩
  intro s d q T p r a e
  let B := budget (max 2 D) k s
  have sb : s ≤ B := LinearBVASS.grow ..
  have ht : Height.bound T (zero d) ≤ B :=
    Nat.le_trans (bound_size a _ (Joint.norm_upper _ (fun _ => Nat.zero_le _)))
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (v s)
        (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  have u : depth T ≤ B := Nat.max_le.mpr ⟨Nat.le_trans a.states sb,ht⟩
  obtain ⟨len,path⟩ := (connect_spec ..).mp (route_valid (Family.solver paths) e)
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (Nat.le_add_left ..) (f (a.up sb) u len path).2

theorem flat_sum (L : List α) (f : α → List Nat) (a : ∀ i, (f i).sum ≤ s) :
    (L.flatMap f).sum ≤ L.length*s := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.flatMap_cons,List.sum_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (a i)

def tagRange (s : Nat) := s*(s*(s*(s*s)))+2*(s*(s*(s*(s*(s+s)))))+s*(s*s)

theorem range_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m} {T : Table D d q} {H : Fin m → Effect d}
      (g : Dimension.Strong T) (o : Fin q) (side : Residue.side T o)
      (cof : Cofinal (system T) o) (gen : Dimension.Generated T H), TableSize s T →
      let solve := Family.solver (d := d) paths
      let N := Dimension.network solve g o side cof gen
      ∀ {a : Effect d} {L}, (∀ i, (a i).natAbs ≤ s) → L ≤ s →
      rangeBound (routing solve N) solve a (Restrict.ceiling a L) ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := route_cost h
  obtain ⟨j,z⟩ := tag_size h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id tagRange := by unfold tagRange; elem_nat
  obtain ⟨k,v⟩ := y
  refine ⟨i+j+k,?_⟩
  intro s d q m T H g o side cof gen ht solve N a L abs le
  let B := budget (max 2 D) (i+j) s
  have sb : s ≤ B := LinearBVASS.grow ..
  have db := Nat.le_trans ht.dim sb
  have qb : (List.finRange q).length ≤ B := by rw [List.length_finRange]; exact Nat.le_trans ht.states sb
  have mag (i) := Nat.le_trans (abs i) sb
  have tr : budget (max 2 D) j s ≤ B := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
  have rt : budget (max 2 D) i s ≤ B := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  suffices p : rangeBound (routing solve N) solve a (Restrict.ceiling a L) ≤ tagRange B by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (Nat.le_trans p (v B)) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  unfold rangeBound tagRange
  apply Nat.add_le_add
  · apply Nat.add_le_add
    · apply Nat.le_trans _ (Nat.mul_le_mul_right _ qb)
      apply flat_sum
      intro p
      have h := z ((table_rows ht).2 p)
      apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans h.2 tr))
      apply Joint.PlaneRank.sum_map
      intro t mem
      exact Nat.le_trans (dot_size mag (fun r => Nat.le_trans (h.1 t mem r) tr))
        (Nat.mul_le_mul_right _ db)
    apply Nat.mul_le_mul_left
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ qb)
    apply flat_sum
    intro p
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ qb)
    apply Joint.PlaneRank.sum_map
    intro r _
    have l : wordMagnitude ((routing solve N).path p r) ≤ B+B := by
      change wordMagnitude ((route solve (N.back p)).val ++ (route solve (g o r)).val) ≤ _
      rw [wordMagnitude_append]
      exact Nat.add_le_add (Nat.le_trans (f ht _) rt) (Nat.le_trans (f ht _) rt)
    exact Nat.le_trans (dot_size mag (fun i => Nat.le_trans (wordEffect_abs_le _ i) l))
      (Nat.mul_le_mul_right _ db)
  apply Nat.le_trans (dot_size mag (t := B) ?_) (Nat.mul_le_mul_right _ db)
  intro i
  split
  · simpa using Nat.le_trans le sb
  exact Nat.zero_le _
end AckermannBVASS.Inventory
