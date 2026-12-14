import TargetFormulaSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Arity Encoding LinearBVASS Relations
variable {S : PlainSystem Nat d}


def tally (r : Transition Nat d) : Transition Nat (d+1) :=
  ⟨r.children,Fin.cases 1 r.update,r.target⟩

def counted (S : PlainSystem Nat d) : PlainSystem Nat (d+1) := ⟨S.rules.map tally⟩

def dropCount (x : Vec (d+1)) : Vec d := fun i => x i.succ

def weightTree (t : Tree d Nat) : Nat :=
  match t with
  | .node _ _ _ ts => (ts.map weightTree).sum+1
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ ts)
  simp; omega

def addCount (t : Tree d Nat) : Tree (d+1) Nat :=
  match t with
  | .node r _ x ts => .node (tally r) (zero _) (Fin.cases (weightTree t) x) (ts.map addCount)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ ts)
  simp; omega

theorem add_root (t : Tree d Nat) :
    (addCount t).root = (t.root.1,Fin.cases (weightTree t) t.root.2) := by
  cases t; rw [addCount]; rfl

theorem add_counted (t : Tree d Nat) (ok : t.Valid S.labelled) :
    (addCount t).Valid (counted S).labelled := by
  induction t using Paint.induct with
  | step r z x ts ih =>
    rw [Tree.Valid] at ok
    obtain ⟨⟨X,m,h⟩,states,eq,kids⟩ := ok
    obtain ⟨a,g,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    change z = zero d at h
    subst z
    rw [addCount,Tree.Valid]
    refine ⟨⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,g,rfl⟩,rfl⟩,rfl⟩,?_,?_,?_⟩
    · simpa only [List.map_map,Function.comp_def,add_root,tally] using states
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [weightTree,tally,zero,sumList,Function.comp_def,add_root,Int.add_comm]
      simpa [tally,sumList,Function.comp_def,add_root,zero] using eq j
    intro u mu
    obtain ⟨v,l,rfl⟩ := List.mem_map.mp mu
    exact ih v l (kids _ l)

theorem height_weight (t : Tree d Nat) : t.height ≤ weightTree t := by
  induction t using Paint.induct with
  | step r z x ts ih =>
    rw [weightTree,Tree.height_node_le]
    exact fun u m => Nat.le_trans (ih _ m) (Siblings.summand (List.mem_map.mpr ⟨_,m,rfl⟩))


def eraseCount (t : Tree (d+1) Nat) : Tree d Nat :=
  match t with
  | .node r _ x ts =>
    .node ⟨r.children,fun i => r.update i.succ,r.target⟩ (zero _) (dropCount x) (ts.map eraseCount)
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem (by assumption : _ ∈ ts)
  simp; omega

theorem erased_root (t : Tree (d+1) Nat) :
    (eraseCount t).root = (t.root.1,dropCount t.root.2) := by
  cases t; rw [eraseCount]; rfl

theorem erase_counted (t : Tree (d+1) Nat) (ok : t.Valid (counted S).labelled) :
    (eraseCount t).Valid S.labelled ∧ weightTree (eraseCount t) = t.root.2 0 := by
  induction t using Paint.induct with
  | step r z x ts ih =>
    rw [Tree.Valid] at ok
    obtain ⟨⟨X,m,h⟩,states,eq,kids⟩ := ok
    obtain ⟨a,g,e⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp g
    change z = zero (d+1) at h
    subst z
    rw [eraseCount]
    constructor
    · rw [Tree.Valid]
      refine ⟨⟨fun x => x = zero d,List.mem_map.mpr ⟨b,hb,?_⟩,rfl⟩,?_,?_,?_⟩
      · simp [tally]
      · simpa only [List.map_map,Function.comp_def,erased_root] using states
      · intro i
        simpa [sumList,Function.comp_def,erased_root,dropCount,zero] using eq i.succ
      intro u mu
      obtain ⟨v,l,rfl⟩ := List.mem_map.mp mu
      exact (ih v l (kids _ l)).1
    rw [weightTree,List.map_map]
    have g := eq 0
    simp [sumList,Function.comp_def,tally,zero] at g
    have e : ts.map (weightTree ∘ eraseCount) = ts.map (fun v => v.root.2 0) :=
      List.map_congr_left (fun v l => (ih _ l (kids _ l)).2)
    rw [e]
    change _ = x 0
    omega

end AckermannBVASS.Joint.Effective.Geometric
