import ReducedSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations

def ClauseSize (D s : Nat) (c : Disjunct n) :=
  Fits D s (c.tests.map liftTest) c.filter

structure FormSize (s : Nat) (F : Form D n) : Prop where
  count : F.body.length ≤ s
  clauses : ∀ c ∈ F.body, ClauseSize D s c

theorem disjunct_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s n} (c : Disjunct n) (le : ∀ t ∈ c.tests, t.dimension ≤ D),
    ClauseSize D s c → Good (budget (max 2 D) k s) (Family.disjunct solve c le) := by
  obtain ⟨i,g⟩ := arithmetic_good
  obtain ⟨j,b⟩ := h
  refine ⟨i+j,?_⟩
  intro s n c le p
  unfold ClauseSize at p
  unfold Family.disjunct
  apply Good.rewrite
  apply Good.project
  obtain ⟨m,f,P,L⟩ := c
  cases L with
  | nil =>
    apply Good.rewrite
    exact (g _ p.arity p.formula).up (mono (Nat.le_max_left ..) (Nat.le_add_right ..) (Nat.le_refl _))
  | cons t ts => exact (b (t::ts) P (by simp) le p).up (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))

theorem form_cost {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s n} (F : Form D n), FormSize s F →
    Good (budget (max 2 D) k s) (Family.formula solve F) := by
  obtain ⟨i,g⟩ := disjunct_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,b⟩ := x.plus (x.times x)
  refine ⟨i+j,?_⟩
  intro s n F h
  let u := budget (max 2 D) i s
  have le : u+u*u ≤ budget (max 2 D) (i+j) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b u) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have lim (c) (m : c ∈ F.body) := g c (F.dim c m) (h.clauses c m)
  constructor
  · unfold Family.formula Family.union
    dsimp only
    apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_left ..) le)
    have count : F.body.attach.length ≤ u :=
      Nat.le_trans (Nat.le_of_eq List.length_attach) (Nat.le_trans h.count (grow ..))
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ count)
    apply PlaneRank.flat_bound
    intro a
    exact Nat.le_trans (Nat.le_of_eq (List.length_map _)) (lim a.val a.property).1
  intro c m
  obtain ⟨a,_,r⟩ := List.mem_flatMap.mp m
  obtain ⟨v,t,rfl⟩ := List.mem_map.mp r
  exact ((lim a.val a.property).2 v t).up (Nat.le_trans (Nat.le_add_right ..) le)

theorem formula_bounds (D : Nat) :
    ∃ k, ∀ {s n} (F : Form D n), FormSize s F →
      let T := budget (max 2 D) k s
      Good T (Family.formula (pathsWithClock D) F) ∧ Good T (Family.formula (viaZero D) F) := by
  obtain ⟨i,g⟩ := form_cost (direct D)
  obtain ⟨j,h⟩ := form_cost (via_limit D)
  exact ⟨i+j,fun F f =>
    ⟨(g _ f).up (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)),
     (h _ f).up (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))⟩⟩
end AckermannBVASS.Joint.Effective.Geometric
