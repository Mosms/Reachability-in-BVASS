import UnrollWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

theorem modulus_size {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {L : Unary.Input D d q}, UnaryRows s L →
      let solve := Family.solver (d := d) paths
      ∀ i, (Unary.tag solve L i).colour.modulus ≤ budget (max 2 D) k s := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power x
  obtain ⟨j,g⟩ := form_cost h
  refine ⟨i+j,?_⟩
  intro s d q L a solve t
  have mem : Unary.tag solve L t ∈ Unary.tags solve L := List.get_mem ..
  generalize Unary.tag solve L t = tag at mem ⊢
  obtain ⟨u,m,e⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,p,rfl⟩ := List.mem_map.mp e
  obtain ⟨v,r,rfl⟩ := List.mem_map.mp p
  unfold budget; rw [iterate_add]
  exact Nat.le_trans ((g _ (a.label u m).size).2 v r).1
    (mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))

def frozenSize (s : Nat) := s+s+(1+s*(s*s))

theorem frozen_size {solve : Unary.Solver D d} {L : Unary.Input D d q}
    (l : d ≤ s) (u : q ≤ s) (b : TagLimit solve L s) :
    PlaneRank.size (Unary.ordinary solve L) ≤ frozenSize s := by
  simp only [PlaneRank.size,UnaryPrune.W,Unary.ordinary,List.length_map,List.length_finRange,
    List.map_map]
  apply Nat.add_le_add (Nat.add_le_add u b.2)
  apply Nat.add_le_add_left
  apply Nat.le_trans (PlaneRank.sum_map _ _ (n := s*s) ?_)
  · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ b.2
  intro i _
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  exact edge_upper _ (b.1 (Unary.tag solve L i) (List.get_mem ..))

def unaryWidth (s : Nat) :=
  unrollSize s s (1+frozenSize s+frozenSize s+(s+(s+actionCost s s s))) (s*(s*2))

theorem unary_elem : Elementary id unaryWidth := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold unaryWidth unrollSize unitWidth linkSize actionCost frozenSize mergeSize; elem_nat

theorem unary_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {L : Unary.Input D d q}, UnaryRows s L → ∀ (le : d ≤ D), D ≤ s → q ≤ s →
      ∀ p r, Width (budget (max 2 D) k s) (Unary.compile (Family.solver paths) L le p r) := by
  obtain ⟨i,f⟩ := modulus_size h
  obtain ⟨j,g⟩ := tag_size h
  obtain ⟨k,y⟩ := unary_elem
  refine ⟨i+j+k,?_⟩
  intro s d q L a le ds qs p r
  let solve := Family.solver (d := d) paths
  let B := budget (max 2 D) (i+j) s
  have sb : s ≤ B := LinearBVASS.grow ..
  have db := Nat.le_trans ds sb
  have lb := Nat.le_trans le db
  have qb := Nat.le_trans qs sb
  have limit : TagLimit solve L B := by
    have t : budget (max 2 D) j s ≤ B := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
    exact ⟨fun z m r => Nat.le_trans ((g a).1 z m r) t,Nat.le_trans (g a).2 t⟩
  have count : Spine.bound (Unary.net solve L) ≤ B*(B*2) := by
    apply Nat.le_trans (PlaneRank.sum_map _ _ (n := B*2) ?_)
    · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ limit.2
    intro z _
    apply Nat.le_trans (Nat.sub_le ..)
    exact Nat.mul_le_mul_right _ (Nat.le_trans (f a z)
      (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)))
  let U := 1+frozenSize B+frozenSize B+(B+(B+actionCost B B B))
  have pb (v w) : Width U (path (Unary.ordinary solve L) v w le) :=
    (path_width (frozen_size lb qb limit) le (Nat.le_trans db (by unfold frozenSize; omega)) v w).up
      (Nat.le_add_right ..)
  have ab (v w) : Width U (Unary.actions solve L v w) := by
    unfold Unary.actions
    apply Width.up (Width.union _ _ (s := B+actionCost B B B) ?_)
    · apply Nat.le_trans _ (Nat.le_add_left ..)
      apply Nat.add_le_add_right
      apply Nat.le_trans (List.length_filter_le ..)
      rw [List.length_finRange]; exact limit.2
    intro z _
    have m := Unary.tag_mem solve L z
    apply ((a.label _ m).action (a.update _ m)).up
    unfold actionCost mergeSize; width_mono
  apply (unroll_width pb ab (Spine.bound (Unary.net solve L)) p r).up
  apply Nat.le_trans _ (show unaryWidth B ≤ budget (max 2 D) (i+j+k) s by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (y B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  unfold unaryWidth unrollSize unitWidth linkSize mergeSize U; width_mono
end AckermannBVASS.Joint.Effective.Geometric
