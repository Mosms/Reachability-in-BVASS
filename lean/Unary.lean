import Unroll

namespace AckermannBVASS.Unary
open Relations Spine

structure Family (F : Form D d) where
  colours : List (CombinationColour F.atVec)
  covers : ∀ v, F.atVec v → ∃ c ∈ colours, c.member v

abbrev Solver (D d : Nat) := (F : Form D d) → Family F

structure Row (D d q : Nat) where
  edge : Edge (Fin q) d
  label : Form D d

abbrev Input (D d q : Nat) := List (Row D d q)

def graph (L : Input D d q) : Graph (Fin q) d :=
  L.map fun r => (r.edge,r.label.atVec)

structure Tag (D d q : Nat) where
  row : Row D d q
  colour : CombinationColour row.label.atVec

variable (solve : Solver D d) (L : Input D d q)

def tags := L.flatMap fun r => (solve r.label).colours.map (Tag.mk r)

def tag (i : Fin (tags solve L).length) := (tags solve L).get i

theorem tag_mem (i : Fin (tags solve L).length) : (tag solve L i).row ∈ L := by
  have ht : tag solve L i ∈ tags solve L := List.get_mem ..
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp ht
  obtain ⟨c,_,eq⟩ := List.mem_map.mp h
  rw [← eq]
  exact hr

theorem locate (r : Row D d q) (hr : r ∈ L) (v : Vec d) (h : r.label.atVec v) :
    ∃ i, (tag solve L i).row = r ∧ (tag solve L i).colour.member v := by
  obtain ⟨c,hc,t⟩ := (solve r.label).covers v h
  have mem : Tag.mk r c ∈ tags solve L :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨c,hc,rfl⟩⟩
  obtain ⟨i,eq⟩ := List.mem_iff_get.mp mem
  change tag solve L i = _ at eq
  exact ⟨i,by rw [eq],by rw [eq]; exact t⟩

def net : Network (Fin q) d (tags solve L).length where
  fixed _ _ _ := False
  slot i p r a := (tag solve L i).row.edge = ⟨p,r,a⟩
  allowed i := (tag solve L i).row.label.atVec
  member i := (tag solve L i).colour.member
  base i := (tag solve L i).colour.base
  modulus i := (tag solve L i).colour.modulus * 2
  large i := by have := (tag solve L i).colour.modulus_pos; omega
  baseOK i := (tag solve L i).colour.base_mem
  lower i := (tag solve L i).colour.dominates_base
  cover i p r a y slot ok := by
    obtain ⟨j,eq,mem⟩ := locate solve L _ (tag_mem solve L i) y ok
    exact ⟨j,by rw [eq]; exact slot,by rw [eq]; exact ok,mem⟩
  merge i ys eq all := by
    apply (tag solve L i).colour.combination ys (fun v hv => (all v hv).2)
    · have := (tag solve L i).colour.modulus_pos
      omega
    · exact ⟨2,eq⟩

def frozenEdge (i : Fin (tags solve L).length) : Edge (Fin q) d :=
  let e := (tag solve L i).row.edge
  ⟨e.source,e.target,addEffect e.update (intVec (tag solve L i).colour.base)⟩

def ordinary : OrdinaryVASS d :=
  ⟨q,(List.finRange (tags solve L).length).map (frozenEdge solve L)⟩

theorem frozen_step (p r : Fin q) (x z : Vec d) :
    step (ordinary solve L).graph p r x z ↔
    ∃ i a, (net solve L).slot i p r a ∧ pay x ((net solve L).base i) a z := by
  constructor
  · rintro ⟨a,X,v,mem,ok,eq⟩
    obtain ⟨e,he,h⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    obtain ⟨i,_,edge⟩ := List.mem_map.mp he
    change v = zero d at ok
    subst v
    have slots := Edge.mk.inj edge
    refine ⟨i,(tag solve L i).row.edge.update,?_,fun j => ?_⟩
    · change (tag solve L i).row.edge = _
      rw [← slots.1,← slots.2.1]
    · have hj := eq j
      rw [← slots.2.2] at hj
      simp only [addEffect,intVec,zero] at hj
      change _ = _ + ((tag solve L i).colour.base j : Int) + _
      omega
  · rintro ⟨i,a,slot,eq⟩
    change (tag solve L i).row.edge = _ at slot
    refine ⟨addEffect a (intVec (tag solve L i).colour.base),fun v => v = zero d,zero d,List.mem_map.mpr ⟨frozenEdge solve L i,
      List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩,?_⟩,rfl,?_⟩
    · have h : frozenEdge solve L i = ⟨p,r,addEffect a (intVec (tag solve L i).colour.base)⟩ := by
        unfold frozenEdge
        rw [slot]
      exact Prod.ext h rfl
    · intro j
      have h := eq j
      simp only [net] at h
      simp only [addEffect,intVec,zero]
      omega

theorem free_step (p r : Fin q) (x z : Vec d) :
    step (graph L) p r x z ↔ FreeStep (net solve L) p x r z := by
  constructor
  · rintro ⟨a,X,v,mem,ok,eq⟩
    obtain ⟨row,hr,h⟩ := List.mem_map.mp mem
    obtain ⟨edge,rfl⟩ := Prod.mk.inj h
    obtain ⟨i,hi,_⟩ := locate solve L row hr v ok
    refine ⟨i,a,v,?_,?_,fun j => ?_⟩
    · change (tag solve L i).row.edge = _
      rwa [hi]
    · change (tag solve L i).row.label.atVec _
      rwa [hi]
    · have := eq j
      omega
  · rintro ⟨i,a,v,slot,ok,eq⟩
    refine ⟨a,(tag solve L i).row.label.atVec,v,
      List.mem_map.mpr ⟨_,tag_mem solve L i,Prod.ext slot rfl⟩,ok,fun j => ?_⟩
    have := eq j
    omega

theorem core_path {p r : Fin q} {x z : Vec d} {k : Nat}
    (run : Run (net solve L) p x k r z) (zeroCost : k = 0) :
    Path (ordinary solve L).graph p x r z := by
  induction run with
  | nil => exact .nil
  | edge _ bad => exact False.elim bad
  | frozen _ slot eq ih =>
    exact (ih zeroCost).trans (.cons ((frozen_step ..).mpr ⟨_,_,slot,eq⟩) .nil)
  | free => omega

theorem path_core {p r : Fin q} {x z : Vec d}
    (run : Path (ordinary solve L).graph p x r z) :
    Run (net solve L) p x 0 r z := by
  induction run with
  | nil => exact .nil
  | cons s _ ih =>
    obtain ⟨_,_,slot,eq⟩ := (frozen_step ..).mp s
    exact chain (k := 0) (l := 0) (.frozen .nil slot eq) ih

theorem exact_path (p r : Fin q) (x z : Vec d) :
    Path (graph L) p x r z ↔ ∃ n, Run (net solve L) p x n r z := by
  constructor
  · intro t
    induction t with
    | nil => exact ⟨0,.nil⟩
    | cons s _ ih =>
      obtain ⟨n,t⟩ := ih
      obtain ⟨_,_,_,slot,ok,eq⟩ := (free_step solve L ..).mp s
      exact ⟨_,chain (.free .nil slot ok eq) t⟩
  · rintro ⟨n,t⟩
    induction t with
    | nil => exact .nil
    | edge _ bad => exact False.elim bad
    | frozen _ slot eq ih =>
      exact ih.trans (.cons ((free_step solve L ..).mpr
        ⟨_,_,_,slot,(net solve L).baseOK _,eq⟩) .nil)
    | free _ slot ok eq ih =>
      exact ih.trans (.cons ((free_step solve L ..).mpr ⟨_,_,_,slot,ok,eq⟩) .nil)

def actions : Matrix D d q := fun p r =>
  Form.union ((List.finRange (tags solve L).length).filter fun i =>
    (tag solve L i).row.edge.source == p && (tag solve L i).row.edge.target == r)
    fun i => (tag solve L i).row.label.action (tag solve L i).row.edge.update

theorem actions_ok : Actions (net solve L) (actions solve L) := by
  intro p r x z
  rw [actions,Form_union_rel]
  simp only [List.mem_filter,List.mem_finRange,true_and,Bool.and_eq_true,beq_iff_eq,Form.action_spec]
  constructor
  · rintro ⟨i,⟨src,dst⟩,v,ok,eq⟩
    refine ⟨i,_,v,?_,ok,eq⟩
    change (tag solve L i).row.edge = _
    rw [← src,← dst]
  · rintro ⟨i,a,v,slot,ok,eq⟩
    change (tag solve L i).row.edge = _ at slot
    exact ⟨i,by simp [slot],v,ok,by rw [slot]; exact eq⟩

def compile (le : d ≤ D) : Matrix D d q :=
  unroll (fun p r => path (ordinary solve L) p r le) (actions solve L) (bound (net solve L))

theorem compile_correct (le : d ≤ D) (p r : Fin q) (x z : Vec d) :
    (compile solve L le p r).rel x z ↔ Path (graph L) p x r z := by
  have hc : Core (net solve L) (fun p r => path (ordinary solve L) p r le) := by
    intro p r x z
    exact (path_spec ..).trans ⟨path_core solve L,fun h => core_path solve L h rfl⟩
  exact (unroll_spec hc (actions_ok solve L) p r x z).trans (exact_path solve L p r x z).symm

end AckermannBVASS.Unary
