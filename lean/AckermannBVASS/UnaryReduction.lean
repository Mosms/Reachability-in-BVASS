import AckermannBVASS.Demands
import AckermannBVASS.PathFormula

namespace AckermannBVASS

def Edge.unaryRule (e : Edge Q d) : Transition Q d := ⟨[e.source], e.update, e.target⟩

def initialRule (q : Q) (x : Vec d) : Transition Q d := ⟨[], intVec x, q⟩

/-- The one-leaf embedding used for the lower bound in Theorem 1.1. -/
def OrdinaryVASS.asBVASS (V : OrdinaryVASS d) (p : Fin V.states) (x : Vec d) :
    PlainSystem (Fin V.states) d :=
  ⟨initialRule p x :: V.edges.map Edge.unaryRule⟩

theorem PlainSystem.rule_iff {S : PlainSystem Q d} {τ : Transition Q d} {z : Vec d} :
    (∃ X, (τ,X) ∈ S.labelled.rules ∧ X z) ↔ τ ∈ S.rules ∧ z = zero d := by
  simp only [PlainSystem.labelled,List.mem_map]
  constructor
  · rintro ⟨X,⟨r,mem,eq⟩,h⟩
    cases eq
    exact ⟨mem,h⟩
  · rintro ⟨hm,hz⟩
    exact ⟨_,⟨τ,hm,rfl⟩,hz⟩

theorem OrdinaryVASS.step_iff {V : OrdinaryVASS d} {p q : Fin V.states} {x y : Vec d} :
    step V.graph p q x y ↔
      ∃ a, (⟨p,q,a⟩ : Edge (Fin V.states) d) ∈ V.edges ∧ equation a (zero d) [x] y := by
  unfold step
  simp only [OrdinaryVASS.graph, List.mem_map]
  constructor
  · rintro ⟨a,X,z,⟨e,mem,eq⟩,hz,h⟩
    cases eq
    change z = zero d at hz
    subst z
    refine ⟨a, mem, fun j => ?_⟩
    have hj := h j
    simp [zero, sumList] at hj ⊢
    omega
  · rintro ⟨a,mem,he⟩
    refine ⟨a, (fun z => z = zero d), zero d, ⟨_,mem,rfl⟩,rfl,fun j => ?_⟩
    have hj := he j
    simp [zero, sumList] at hj ⊢
    omega

theorem initial_reachable (V : OrdinaryVASS d) (p : Fin V.states) (x : Vec d) :
    Reach (V.asBVASS p x).labelled p x := by
  refine ⟨.node (initialRule p x) (zero d) x [], rfl, ?_⟩
  rw [Tree.Valid]
  refine ⟨PlainSystem.rule_iff.mpr ⟨by simp [OrdinaryVASS.asBVASS], rfl⟩, rfl, ?_, ?_⟩
  · intro j
    simp [initialRule,intVec,zero,sumList]
  · simp

theorem reachable_step (V : OrdinaryVASS d) {p q r : Fin V.states} {x y z : Vec d}
    (hx : Reach (V.asBVASS p x).labelled q y) (hy : step V.graph q r y z) :
    Reach (V.asBVASS p x).labelled r z := by
  obtain ⟨t,ht,hvalid⟩ := hx
  obtain ⟨a,ha,he⟩ := OrdinaryVASS.step_iff.mp hy
  let e : Edge (Fin V.states) d := ⟨q,r,a⟩
  have mem : e.unaryRule ∈ (V.asBVASS p x).rules :=
    List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,ha,rfl⟩)
  refine ⟨.node e.unaryRule (zero d) z [t],rfl,?_⟩
  rw [Tree.Valid]
  refine ⟨PlainSystem.rule_iff.mpr ⟨mem,rfl⟩, ?_, ?_, ?_⟩
  · simp [Edge.unaryRule,e,ht]
  · simpa [Edge.unaryRule,e,ht] using he
  · intro u hu
    have hu' := List.mem_singleton.mp hu
    subst u
    exact hvalid

private theorem path_reachable (V : OrdinaryVASS d) {p q r : Fin V.states} {init x y : Vec d}
    (path : Path V.graph q x r y) (start : Reach (V.asBVASS p init).labelled q x) :
    Reach (V.asBVASS p init).labelled r y := by
  induction path with
  | nil => exact start
  | cons edge _ hk => exact hk (reachable_step V start edge)

private theorem valid_tree_unary (V : OrdinaryVASS d) (p : Fin V.states) (start : Vec d)
    (t : Tree d (Fin V.states)) (valid : t.Valid (V.asBVASS p start).labelled) :
    Path V.graph p start t.root.1 t.root.2 := by
  cases t with
  | node τ z x ts =>
    rw [Tree.Valid] at valid
    obtain ⟨mem,hStates,app,hChildren⟩ := valid
    obtain ⟨hr,hz⟩ := PlainSystem.rule_iff.mp mem
    subst z
    change τ ∈ initialRule p start :: V.edges.map Edge.unaryRule at hr
    rcases List.mem_cons.mp hr with rfl | hm
    · have hnil : ts = [] := List.map_eq_nil_iff.mp hStates
      subst ts
      have hval : x = start := by
        funext j
        have hj := app j
        simp [initialRule,intVec,zero,sumList] at hj
        omega
      subst x
      exact .nil
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp hm
      cases ts with
      | nil => simp [Edge.unaryRule] at hStates
      | cons t ts =>
        have h := List.cons.inj hStates
        have hnil : ts = [] := List.map_eq_nil_iff.mp h.2
        subst ts
        have stepT : step V.graph t.root.1 e.target t.root.2 x := by
          have hState : t.root.1 = e.source := h.1
          rw [hState]
          exact OrdinaryVASS.step_iff.mpr ⟨e.update, by cases e; exact he, app⟩
        have pref := valid_tree_unary V p start t (hChildren _ (by simp))
        exact pref.trans (.cons stepT .nil)
termination_by sizeOf t

theorem OrdinaryVASS.reach_iff (V : OrdinaryVASS d) (p q : Fin V.states) (x y : Vec d) :
    Reach (V.asBVASS p x).labelled q y ↔ Path V.graph p x q y := by
  constructor
  · rintro ⟨t,ht,hv⟩
    simpa [ht] using valid_tree_unary V p x t hv
  · intro h
    exact path_reachable V h (initial_reachable V p x)

end AckermannBVASS
