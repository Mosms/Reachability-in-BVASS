import AckermannBVASS.PruningMarks

namespace AckermannBVASS

structure PruneLabel (d q : Nat) where
  rule : Transition (Fin q) d
  choice : Vec d
  value : Vec d
  marked : MarkMask d

abbrev PruneKey (d q : Nat) := Fin q × MarkMask d × Vec d

namespace PruneLabel

def key (a : PruneLabel d q) : PruneKey d q :=
  (a.rule.target,a.marked,fun j => if a.marked j then 0 else a.value j)

def inherited (cs : List (PruneKey d q)) : MarkMask d :=
  fun j => cs.any fun c => c.2.1 j

theorem inherited_iff (cs : List (PruneKey d q)) (j : Fin d) :
    inherited cs j = true ↔ ∃ c ∈ cs, c.2.1 j = true :=
  List.any_eq_true

def Bounded (B : PruneBounds) (a : PruneLabel d q) : Prop :=
  ∃ cs : List (Fin d), cs.length = a.marked.level ∧
    (∀ j, j ∈ cs ↔ a.marked j = false) ∧
    ∀ i (hi : i < cs.length), a.value cs[i] < B.threshold (cs.length-i)

def Local (S : System (Fin q) d) (B : PruneBounds)
    (a : PruneLabel d q) (cs : List (PruneKey d q)) : Prop :=
  (∃ X, (a.rule,X) ∈ S.rules ∧ X a.choice) ∧
    cs.map Prod.fst = a.rule.children ∧ Bounded B a ∧
    a.marked.Includes (inherited cs) ∧
    ∀ j, inherited cs j = false →
      (a.value j : Int) = a.rule.update j + (a.choice j : Int) +
        (sumList (cs.map fun c => c.2.2) j : Int) ∧
      (a.marked j = true → B.threshold (a.marked.level+1) ≤ a.value j)

theorem child_included {S : System (Fin q) d} {B : PruneBounds}
    {a c : PruneLabel d q} {cs : List (PruneLabel d q)}
    (h : Local S B a (cs.map key)) (mem : c ∈ cs) : a.marked.Includes c.marked := by
  intro j hj
  apply h.2.2.2.1
  exact (inherited_iff _ _).mpr ⟨c.key,List.mem_map.mpr ⟨c,mem,rfl⟩,hj⟩

theorem inherited_masked_sum {cs : List (PruneLabel d q)} {j : Fin d}
    (h : inherited (cs.map key) j = false) :
    sumList ((cs.map key).map fun c => c.2.2) j =
      sumList (cs.map PruneLabel.value) j := by
  simp only [sumList,List.map_map]
  congr 1
  apply List.map_congr_left
  intro c hc
  have undecided : c.marked j = false := by
    cases eq : c.marked j
    · rfl
    · have impossible := (inherited_iff _ _).mpr
        ⟨c.key,List.mem_map.mpr ⟨c,hc,rfl⟩,eq⟩
      simp [h] at impossible
  simp [key,Function.comp_def,undecided]

def ofNode (B : PruneBounds) (τ : Transition (Fin q) d) (z x : Vec d)
    (cs : List (RecordTree (PruneLabel d q))) : PruneLabel d q :=
  let K := inherited (cs.map (key ∘ RecordTree.label))
  ⟨τ,z,x,MarkMask.mark B x K⟩

theorem ofNode_local {S : System (Fin q) d} (B : PruneBounds) (τ : Transition (Fin q) d)
    (z x : Vec d) (cs : List (RecordTree (PruneLabel d q)))
    (rule : ∃ X, (τ,X) ∈ S.rules ∧ X z)
    (states : cs.map (fun c => c.label.rule.target) = τ.children)
    (values : equation τ.update z (cs.map (fun c => c.label.value)) x) :
    Local S B (ofNode B τ z x cs) ((cs.map RecordTree.label).map key) := by
  let K := inherited (cs.map (key ∘ RecordTree.label))
  have mark_eq : (ofNode B τ z x cs).marked = MarkMask.mark B x K := rfl
  have inherit_eq : inherited ((cs.map RecordTree.label).map key) = K := by
    rw [List.map_map]
  refine ⟨rule,?_,?_,?_,?_⟩
  · simpa [ofNode,key,List.map_map,Function.comp_def] using states
  · exact MarkMask.unmarked_bounds B x K
  · rw [mark_eq,inherit_eq]
    exact MarkMask.mark_includes B x K
  · intro j hj
    have sumEq := inherited_masked_sum hj
    rw [sumEq,List.map_map]
    refine ⟨values j,?_⟩
    intro marked
    exact MarkMask.newly_marked_bound B x K j marked (inherit_eq ▸ hj)

end PruneLabel

namespace RecordTree

def toRun (output : PruneLabel d q → List (Tree d (Fin q)) → Vec d)
    (t : RecordTree (PruneLabel d q)) : Tree d (Fin q) :=
  match t with
  | .node a cs =>
    let children := cs.attach.map fun c => toRun output c.val
    .node a.rule a.choice (output a children) children
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp only [RecordTree.node.sizeOf_spec]
  omega

theorem toRun_root (output : PruneLabel d q → List (Tree d (Fin q)) → Vec d)
    (t : RecordTree (PruneLabel d q)) : (t.toRun output).root.1 = t.label.rule.target := by
  cases t
  rw [toRun]
  rfl

def original (t : RecordTree (PruneLabel d q)) : Tree d (Fin q) :=
  t.toRun fun a _ => a.value

@[simp] theorem original_value (t : RecordTree (PruneLabel d q)) : t.original.root.2 = t.label.value := by
  cases t
  rw [original,toRun]
  rfl

def recompute (t : RecordTree (PruneLabel d q)) : Tree d (Fin q) :=
  t.toRun fun a cs => fun j =>
    (a.rule.update j + (a.choice j : Int) + (sumList (cs.map (fun u => u.root.2)) j : Int)).toNat

theorem Subtree.project {u t : RecordTree (PruneLabel d q)}
    (h : u.Subtree t) (output : PruneLabel d q → List (Tree d (Fin q)) → Vec d) :
    (u.toRun output).Subtree (t.toRun output) := by
  induction h with
  | self => exact .self _
  | child mem _ ih =>
    rw [RecordTree.toRun]
    apply Tree.Subtree.descend _ ih
    exact List.mem_map.mpr ⟨⟨_,mem⟩,by simp,rfl⟩

theorem Pruning.project {t u : RecordTree (PruneLabel d q)}
    (h : Pruning PruneLabel.key t u)
    (old new : PruneLabel d q → List (Tree d (Fin q)) → Vec d) :
    (t.toRun old).Pruning (u.toRun new) := by
  let m₁ (t u : RecordTree (PruneLabel d q)) := (t.toRun old).Pruning (u.toRun new)
  let m₂ (cs ds : List (RecordTree (PruneLabel d q))) :=
    Pointwise Tree.Pruning (cs.attach.map (fun c => c.val.toRun old))
      (ds.attach.map (fun c => c.val.toRun new))
  refine Pruning.rec (motive_1 := fun t u _ => m₁ t u)
    (motive_2 := fun cs ds _ => m₂ cs ds) ?_ ?_ ?_ ?_ h
  · intro cs ds a _ ih
    change (toRun old (node a cs)).Pruning (toRun new (node a ds))
    rw [toRun,toRun]
    exact .retain ih
  · intro cs c a t u mem under keyEq _ ih
    change (toRun old (node a cs)).Pruning (toRun new u)
    apply Tree.Pruning.skip ((Subtree.child mem under).project old) _ ih
    rw [toRun_root,toRun_root]
    exact congrArg Prod.fst keyEq
  · exact .nil
  · intro x y xs ys _ _ head tail
    change Pointwise Tree.Pruning ((x :: xs).attach.map (fun c => c.val.toRun old))
      ((y :: ys).attach.map (fun c => c.val.toRun new))
    simp only [List.attach_cons,List.map_cons,List.map_map,Function.comp_def]
    exact .cons head tail

end RecordTree

namespace Tree

def annotate (B : PruneBounds) (t : Tree d (Fin q)) : RecordTree (PruneLabel d q) :=
  match t with
  | .node τ z x ts =>
    let cs := ts.attach.map fun c => annotate B c.val
    .node (PruneLabel.ofNode B τ z x cs) cs
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem c.property
  simp only [Tree.node.sizeOf_spec]
  omega

theorem annotate_root (B : PruneBounds) (t : Tree d (Fin q)) :
    ((t.annotate B).label.rule.target,(t.annotate B).label.value) = t.root := by
  cases t
  rw [annotate]
  rfl

theorem annotate_good {S : System (Fin q) d} (B : PruneBounds) (t : Tree d (Fin q))
    (valid : t.Valid S) :
    RecordTree.Good (fun a cs => PruneLabel.Local S B a (cs.map PruneLabel.key)) (t.annotate B) := by
  cases t with
  | node τ z x ts =>
    rw [annotate,RecordTree.Good,Valid] at *
    let cs := ts.attach.map fun c => annotate B c.val
    change PruneLabel.Local S B (PruneLabel.ofNode B τ z x cs)
      ((cs.map RecordTree.label).map PruneLabel.key) ∧ _
    have states : cs.map (fun c => c.label.rule.target) = ts.map (fun c => c.root.1) := by
      simp only [cs,List.map_map,Function.comp_def]
      rw [← List.attach_map_val (l := ts) (f := fun c => c.root.1)]
      apply List.map_congr_left
      intro c _
      exact congrArg Prod.fst (annotate_root B c.val)
    have values : cs.map (fun c => c.label.value) = ts.map (fun c => c.root.2) := by
      simp only [cs,List.map_map,Function.comp_def]
      rw [← List.attach_map_val (l := ts) (f := fun c => c.root.2)]
      apply List.map_congr_left
      intro c _
      exact congrArg Prod.snd (annotate_root B c.val)
    refine ⟨PruneLabel.ofNode_local B τ z x cs valid.1 (states.trans valid.2.1)
      (values.symm ▸ valid.2.2.1),?_⟩
    intro u hu
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hu
    exact annotate_good B c.val (valid.2.2.2 c.val c.property)
termination_by sizeOf t
decreasing_by
  subst t
  have h := List.sizeOf_lt_of_mem c.property
  simp only [Tree.node.sizeOf_spec]
  omega

theorem annotate_original (B : PruneBounds) (t : Tree d (Fin q)) : (t.annotate B).original = t := by
  cases t with
  | node τ z x ts =>
    rw [annotate,RecordTree.original,RecordTree.toRun]
    let cs := ts.attach.map fun c => annotate B c.val
    have eq : cs.attach.map (fun c => c.val.original) = ts := by
      have map := List.attach_map_val (l := cs) (f := RecordTree.original)
      rw [map]
      simp only [cs,List.map_map,Function.comp_def]
      have all : (ts.attach.map fun c => (annotate B c.val).original) = ts.attach.map Subtype.val := by
        apply List.map_congr_left
        intro c _
        exact annotate_original B c.val
      rw [all,List.attach_map_subtype_val]
    change Tree.node τ z x (cs.attach.map fun c => c.val.original) = Tree.node τ z x ts
    rw [eq]
termination_by sizeOf t
decreasing_by
  subst t
  have h := List.sizeOf_lt_of_mem c.property
  simp only [Tree.node.sizeOf_spec]
  omega

end Tree

end AckermannBVASS
