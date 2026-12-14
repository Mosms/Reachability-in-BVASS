import OrdinaryRank

namespace AckermannBVASS.Joint
open scoped Classical

variable (V : OrdinaryVASS d)

theorem single_walk (p q : Fin V.states) (a : Effect d) :
    V.walk? p q [a] = true ↔ V.edge p q a := by
  rw [V.walk_correct]
  constructor
  · intro h
    cases h with
    | cons e t => cases t; exact e
  · exact fun h => .cons h .nil

abbrev induced (L : List (Fin V.states)) : OrdinaryVASS d :=
  ⟨L.length,(List.finRange L.length).flatMap fun i =>
    (List.finRange L.length).flatMap fun j =>
    ((V.edges.map Edge.update).filter fun a => V.walk? (L.get i) (L.get j) [a]).map
      fun a => ⟨i,j,a⟩⟩

variable (L : List (Fin V.states))

theorem edge (i j : Fin L.length) (a : Effect d) :
    (induced V L).edge i j a ↔ V.edge (L.get i) (L.get j) a := by
  unfold OrdinaryVASS.edge
  simp only [induced,List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,
    List.mem_filter,single_walk,Edge.mk.injEq]
  constructor
  · rintro ⟨_,_,_,⟨_,g⟩,rfl,rfl,rfl⟩
    exact g
  · intro e
    exact ⟨i,j,a,⟨⟨_,e,rfl⟩,e⟩,rfl,rfl,rfl⟩

theorem rank (h : Rank V r) : Rank (induced V L) r := by
  obtain ⟨G,len,all⟩ := h
  refine ⟨G,len,?_⟩
  have walk {i j : Fin L.length} {w} (h : EffectWalk (induced V L).edge i j w) :
      EffectWalk V.edge (L.get i) (L.get j) w := by
    induction h with
    | nil => exact .nil
    | cons e _ ih => exact .cons ((edge ..).mp e) ih
  exact fun _ _ path => all _ _ (walk path)

theorem step_iff (i j : Fin L.length) (x y : Vec d) :
    AckermannBVASS.step (induced V L).graph i j x y ↔ AckermannBVASS.step V.graph (L.get i) (L.get j) x y := by
  rw [OrdinaryVASS.step_iff,OrdinaryVASS.step_iff]
  apply exists_congr; intro a
  exact and_congr (edge ..) Iff.rfl

def Within (p : Fin V.states) (x : Vec d) (q : Fin V.states) (y : Vec d) :=
  ∃ i j, L.get i = p ∧ L.get j = q ∧ Path (induced V L).graph i x j y

theorem within_back (h : Within V L p x q y) : Path V.graph p x q y := by
  obtain ⟨i,j,rfl,rfl,path⟩ := h
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons ((step_iff ..).mp e) ih

theorem within_nil (m : p ∈ L) (x : Vec d) : Within V L p x p x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp m
  exact ⟨i,i,rfl,rfl,.nil⟩

theorem within_cons (m : p ∈ L) (e : AckermannBVASS.step V.graph p i x z) (h : Within V L i z q y) :
    Within V L p x q y := by
  obtain ⟨u,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨t,v,rfl,rfl,path⟩ := h
  exact ⟨u,v,rfl,rfl,.cons ((step_iff ..).mpr e) path⟩

structure Cut where
  left : List (Fin V.states)
  right : List (Fin V.states)
  l : left.length < V.states
  r : right.length < V.states
  cover : ∀ p, p ∈ left ∨ p ∈ right
  closed : ∀ p q a, V.edge p q a → p ∈ right → q ∈ right

theorem cut (no : ¬ Strong V) : Nonempty (Cut V) := by
  unfold Strong at no
  obtain ⟨p,h⟩ := Classical.not_forall.mp no
  obtain ⟨q,hq⟩ := Classical.not_forall.mp h
  let R := fun i => ∃ w, EffectWalk V.edge p i w
  have lt (f : Fin V.states → Bool) (a : Fin V.states) (ha : f a = false) :
      ((List.finRange V.states).filter f).length < V.states := by
    obtain ⟨u,v,eq⟩ := List.append_of_mem (List.mem_finRange a)
    have e := congrArg List.length eq
    simp at e
    rw [eq,List.filter_append,List.filter_cons_of_neg (by simp [ha]),List.length_append]
    have := List.length_filter_le f u
    have := List.length_filter_le f v
    omega
  refine ⟨⟨(List.finRange _).filter (fun i => decide (¬ R i)),(List.finRange _).filter
    (fun i => decide (R i)),lt _ p (by simp [show R p from ⟨[],.nil⟩]),
    lt _ q (by simp [show ¬ R q from hq]),?_,?_⟩⟩
  · intro i; simp; exact (Classical.em _).symm
  · simp only [List.mem_filter,List.mem_finRange,true_and,decide_eq_true_eq]
    rintro i j a e ⟨w,g⟩
    exact ⟨_,g.append (.cons e .nil)⟩

end AckermannBVASS.Joint
