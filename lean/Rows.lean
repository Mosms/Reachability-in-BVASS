import Trees

namespace AckermannBVASS.Rows
open Relations Rank Spine Trees
abbrev Table (D d q : Nat) := List (Transition (Fin q) d × Form D d)

def system (T : Table D d q) : System (Fin q) d :=
  ⟨T.map fun t => (t.1,t.2.atVec)⟩

def labels (T : Table D d q) (ps : List (Fin q)) (r : Fin q) :=
  T.filter fun t => t.1.children == ps && t.1.target == r

theorem used (T : Table D d q) (ps : List (Fin q)) (r : Fin q) (a : Effect d) :
    rule (system T) ps r a ↔ ∃ t ∈ labels T ps r, ∃ v, t.2.atVec v ∧
      a = addEffect t.1.update (intVec v) := by
  simp only [rule,system,List.mem_map,labels,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨b,X,v,⟨⟨e,F⟩,mem,eq⟩,ok,rfl⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,⟨mem,rfl,rfl⟩,v,ok,rfl⟩
  · rintro ⟨⟨⟨cs,b,u⟩,F⟩,⟨mem,h,g⟩,v,ok,rfl⟩
    change cs = ps at h
    change u = r at g
    subst cs u
    exact ⟨b,F.atVec,v,⟨_,mem,rfl⟩,ok,rfl⟩

def liftRows (p r : Fin q) (L : Table D d q) : Unary.Input D d q :=
  L.map fun t => ⟨⟨p,r,t.1.update⟩,t.2⟩

def effects (U : Unary.Input D d q) (p r : Fin q) (a : Effect d) :=
  ∃ t ∈ U, t.edge.source = p ∧ t.edge.target = r ∧
    ∃ v, t.label.atVec v ∧ a = addEffect t.edge.update (intVec v)

def collect (T : Fin q → Fin q → Table D d q) :=
  (List.finRange q).flatMap fun p => (List.finRange q).flatMap fun r => liftRows p r (T p r)

theorem collect_spec (T : Fin q → Fin q → Table D d q) (p r : Fin q) (a : Effect d) :
    effects (collect T) p r a ↔ ∃ t ∈ T p r, ∃ v, t.2.atVec v ∧
      a = addEffect t.1.update (intVec v) := by
  simp only [effects,collect,List.mem_flatMap,List.mem_finRange,true_and,liftRows,List.mem_map]
  constructor
  · rintro ⟨_,⟨u,w,t,h,rfl⟩,rfl,rfl,v,hv,rfl⟩
    exact ⟨t,h,v,hv,rfl⟩
  · rintro ⟨t,h,v,hv,rfl⟩
    exact ⟨_,⟨p,r,t,h,rfl⟩,rfl,rfl,v,hv,rfl⟩

def singles (T : Table D d q) := collect fun p r => labels T [p] r
def twins (T : Table D d q) (s : Fin q) :=
  collect fun p r => labels T [p,s] r ++ labels T [s,p] r

theorem singles_spec (T : Table D d q) (p r : Fin q) (a : Effect d) :
    effects (singles T) p r a ↔ rule (system T) [p] r a := by
  rw [singles,collect_spec,used]

theorem twins_spec (T : Table D d q) (s p r : Fin q) (a : Effect d) :
    effects (twins T s) p r a ↔ rule (system T) [p,s] r a ∨ rule (system T) [s,p] r a := by
  rw [twins,collect_spec,used,used]
  simp only [List.mem_append,or_and_right,exists_or]

def Move (U : Unary.Input D d q) (p r : Fin q) (x z : Vec d) :=
  ∃ a, effects U p r a ∧ ∀ j, (z j : Int) = (x j : Int) + a j

theorem step_spec (U : Unary.Input D d q) (p r : Fin q) (x z : Vec d) :
    step (Unary.graph U) p r x z ↔ Move U p r x z := by
  simp only [step,Unary.graph,List.mem_map,Move,effects]
  constructor
  · rintro ⟨a,X,v,⟨⟨e,F⟩,mem,eq⟩,ok,h⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨_,⟨_,mem,rfl,rfl,v,ok,rfl⟩,fun j => by simpa [addEffect,intVec,Int.add_assoc] using h j⟩
  · rintro ⟨_,⟨⟨⟨u,w,a⟩,F⟩,mem,h,g,v,ok,rfl⟩,eq⟩
    change u = p at h
    change w = r at g
    subst u w
    exact ⟨a,F.atVec,v,⟨_,mem,rfl⟩,ok,fun j => by simpa [addEffect,intVec,Int.add_assoc] using eq j⟩

def pairs (T : Table D d q) : Pairs D d q := fun s p r =>
  Form.union (labels T [p,s] r ++ labels T [s,p] r) fun t => t.2.action t.1.update

theorem pairs_spec (T : Table D d q) (Z : Fin q → Vec d → Prop) :
    PairSpec (grammar (system T) Z) (pairs T) := by
  intro s p r x z
  simp only [pairs,Form_union_rel,Form.action_spec,grammar,← twins_spec,twins,collect_spec]
  constructor
  · rintro ⟨t,h,v,ok,eq⟩
    refine ⟨_,⟨t,h,v,ok,rfl⟩,fun j => ?_⟩
    simp only [addEffect,intVec]
    have := eq j
    omega
  · rintro ⟨_,⟨t,h,v,ok,rfl⟩,eq⟩
    refine ⟨t,h,v,ok,fun j => ?_⟩
    have := eq j
    simp only [addEffect,intVec] at this
    omega

end AckermannBVASS.Rows
