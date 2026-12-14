import LiftedSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Inventory Rows UnaryPrune

def graphWeight (s : Nat) := 1+s*(s*(s+s))
def routeMax (s : Nat) := s+s*graphWeight s
def cyclesMax (s : Nat) := s*(s+1)^s
def cycleMax (s : Nat) := cyclesMax s*(s+s+s)*(1+graphWeight s)
def planMax (s : Nat) :=
  cycleMax s + cyclesMax s + routeMax s + s*periodCost (s+routeMax s)

theorem plan_elem : Elementary id planMax := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have u : Elementary id graphWeight := by unfold graphWeight; elem_nat
  have v : Elementary id routeMax := by unfold routeMax; elem_nat
  have w : Elementary id cyclesMax := by unfold cyclesMax; elem_nat
  have z : Elementary id cycleMax := by unfold cycleMax; elem_nat
  have y : Elementary id periodCost := by unfold periodCost labelCost; elem_nat
  have j := y.compose (p := fun s => s+routeMax s) (x.plus v)
  unfold planMax; elem_nat

theorem graph_weight {T : Table D d q} {paths : Family.Paths D}
    (dim : d ≤ s) (l : (tags T paths).length ≤ s) (h : ∀ t ∈ tags T paths, TagFits s t) :
    W (baseGraph T paths) ≤ graphWeight s := by
  apply Nat.add_le_add_left
  simp only [baseGraph,List.map_map]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  apply PlaneRank.sum_map
  intro t m
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ dim)
  apply edge_upper
  intro i
  have a := h t m
  apply Nat.le_trans (Int.natAbs_add_le ..)
  exact Nat.add_le_add (a.1 i)
    (by simpa [intVec] using Nat.le_trans (norm_covers t.colour.base i) a.2.2.2.1)

theorem plan_cycles (V : OrdinaryVASS d) (l : V.states ≤ s) (g : V.edges.length ≤ s) :
    V.shortCycles.length ≤ cyclesMax s := by
  have a := Flat.number_words (V.edges.map Edge.update) V.states
  rw [List.length_map] at a
  apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := (V.edges.length+1)^V.states) ?_)
  · rw [List.length_finRange]
    exact Nat.mul_le_mul l (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ g) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) l))
  intro i
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) a

theorem plan_size {T : Table D d q} {paths : Family.Paths D} (g : Dimension.Strong T)
    (o : Fin q) (dim : d ≤ s) (states : q ≤ s)
    (l : (tags T paths).length ≤ s) (h : ∀ t ∈ tags T paths, TagFits s t) :
    Planned (short T (height T)) (data T paths g o) (planMax s) := by
  let V := baseGraph T paths
  have a : W V ≤ graphWeight s := graph_weight dim l h
  have b : routeSize V ≤ routeMax s := Nat.add_le_add states (Nat.mul_le_mul states a)
  have c := plan_cycles V states (by simpa [V,baseGraph] using l)
  have e : cycleSize V ≤ cycleMax s :=
    Nat.mul_le_mul (Nat.mul_le_mul c (Nat.add_le_add (Nat.add_le_add states states) states))
      (Nat.add_le_add_left a _)
  have inc := Nat.le_add_right s (routeMax s)
  apply (data_plan T paths g o (fun t m => tag_fits_up (h t m) inc)
    (Nat.le_trans b (Nat.le_add_left ..)) (Nat.le_trans dim inc)).up
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add e c) b) (Nat.mul_le_mul_right _ l)

theorem planned_bound {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q), TableSize s T →
      Planned (short T (height T)) (data T paths g o) (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := inventory_tags h
  obtain ⟨j,b⟩ := plan_elem
  refine ⟨i+j,?_⟩
  intro s d q T g o a
  obtain ⟨l,t⟩ := f a
  apply (plan_size g o (Nat.le_trans a.dim (grow ..)) (Nat.le_trans a.states (grow ..)) l t).up
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (b _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
