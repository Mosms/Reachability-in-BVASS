import ReverseWeight
import FibreCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Trees Siblings

structure UnaryRows (s : Nat) (U : Unary.Input D d q) : Prop where
  len : U.length ≤ s*(s*(s+s))
  update : ∀ t ∈ U, ∀ j, (t.edge.update j).natAbs ≤ s
  label : ∀ t ∈ U, Width s t.label

theorem collect_limit {T : Table D d q} (a : TableSize s T)
    {F : Fin q → Fin q → Table D d q} (l : ∀ p r, (F p r).length ≤ s+s)
    (sub : ∀ p r, F p r ⊆ T) : UnaryRows s (collect F) := by
  have k : (List.finRange q).length ≤ s := by rw [List.length_finRange]; exact a.states
  constructor
  · apply Nat.le_trans _ (Nat.mul_le_mul_right _ k)
    apply PlaneRank.flat_bound
    intro p
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ k)
    apply PlaneRank.flat_bound
    intro r
    rw [liftRows,List.length_map]; exact l p r
  · intro t m
    simp only [collect,List.mem_flatMap,liftRows,List.mem_map] at m
    obtain ⟨p,_,r,_,v,h,rfl⟩ := m
    exact a.updates _ (sub p r h)
  intro t m
  simp only [collect,List.mem_flatMap,liftRows,List.mem_map] at m
  obtain ⟨p,_,r,_,v,h,rfl⟩ := m
  exact a.labels _ (sub p r h)

theorem table_rows {T : Table D d q} (h : TableSize s T) :
    UnaryRows s (singles T) ∧ ∀ p, UnaryRows s (twins T p) := by
  have l (L : List (Fin q)) (r : Fin q) : (labels T L r).length ≤ s :=
    Nat.le_trans (List.length_filter_le _ _) h.rows
  constructor
  · exact collect_limit h (fun _ _ => Nat.le_trans (l ..) (Nat.le_add_right ..))
      (fun _ _ _ m => (List.mem_filter.mp m).1)
  intro p
  apply collect_limit h
  · intro i j
    rw [List.length_append]; exact Nat.add_le_add (l ..) (l ..)
  intro i j t m
  rcases List.mem_append.mp m with e | e <;> exact (List.mem_filter.mp e).1

theorem flat_on (f : α → List β) (L : List α) (h : ∀ x ∈ L, (f x).length ≤ n) :
    (L.flatMap f).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm _ n]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih (fun y m => h y (List.mem_cons_of_mem _ m)))

def TagLimit (solve : Unary.Solver D d) (U : Unary.Input D d q) (R : Nat) :=
  Siblings.tagBound solve U R ∧ (Unary.tags solve U).length ≤ R

theorem tag_size {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q} {U : Unary.Input D d q}, UnaryRows s U →
      TagLimit (Family.solver solve) U (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power
    (show Elementary id (fun s : Nat => s) from initial fun _ => Nat.le_refl _)
  obtain ⟨j,g⟩ := form_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s : Nat => s+s+s*(s*(s+s))*s) := by elem_nat
  obtain ⟨k,b⟩ := y
  refine ⟨i+j+k,?_⟩
  intro s d q U a
  let v := budget (max 2 D) (i+j) s
  have l : s ≤ v := LinearBVASS.grow ..
  have le : v+v+v*(v*(v+v))*v ≤ budget (max 2 D) (i+j+k) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b v) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have w (t) (m : t ∈ U) : Good v (Family.formula solve t.label) := by
    apply (g _ (a.label t m).size).up
    unfold v budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (f s)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  constructor
  · intro t m r
    obtain ⟨u,p,e⟩ := List.mem_flatMap.mp m
    obtain ⟨c,o,rfl⟩ := List.mem_map.mp e
    obtain ⟨v',m',rfl⟩ := List.mem_map.mp o
    have n := ((w u p).2 _ m').2.1
    apply Nat.le_trans (Int.natAbs_add_le ..) (Nat.le_trans _ (Nat.le_trans (Nat.le_add_right ..) le))
    exact Nat.add_le_add (Nat.le_trans (a.update u p r) l)
      (by simpa using Nat.le_trans (norm_covers v'.base r) n)
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_left ..) le)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans a.len
    (Nat.mul_le_mul l (Nat.mul_le_mul l (Nat.add_le_add l l)))))
  apply flat_on
  intro t m
  simp only [Family.solver,List.length_map]
  exact (w t m).1
end AckermannBVASS.Joint.Effective.Geometric
