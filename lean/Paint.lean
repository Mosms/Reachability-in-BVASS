import Expand

namespace AckermannBVASS.Paint

theorem induct {P : Tree d Q → Prop}
    (step : ∀ τ z x ts, (∀ u ∈ ts, P u) → P (.node τ z x ts)) (t : Tree d Q) : P t := by
  refine Tree.rec (motive_1 := P) (motive_2 := fun ts => ∀ u ∈ ts, P u)
    step (by simp) ?_ t
  intro u us hu rest v h
  rcases List.mem_cons.mp h with rfl | m
  · exact hu
  exact rest v m

def rename (f : Q → R) (τ : Transition Q d) : Transition R d :=
  ⟨τ.children.map f,τ.update,f τ.target⟩

def erase (f : Q → R) (t : Tree d Q) : Tree d R :=
  match t with
  | .node τ z x ts => .node (rename f τ) z x (ts.map (erase f))
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem (by assumption : _ ∈ ts)
  simp; omega

@[simp] theorem root (f : Q → R) (t : Tree d Q) :
    (erase f t).root = (f t.root.1,t.root.2) := by cases t; rw [erase]; rfl

theorem height (f : Q → R) (t : Tree d Q) : (erase f t).height ≤ t.height := by
  induction t using induct with
  | step τ z x ts ih =>
    rw [erase]
    have pos := (Tree.node τ z x ts).height_pos
    generalize eq : (Tree.node τ z x ts).height = n at *
    cases n with
    | zero => omega
    | succ n =>
      apply Tree.height_node_le.mpr
      intro u h
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
      exact Nat.le_trans (ih v hv) (Tree.height_node_le.mp (Nat.le_of_eq eq) v hv)

theorem subtree (f : Q → R) {t u : Tree d Q} (sub : t.Subtree u) :
    (erase f t).Subtree (erase f u) := by
  induction sub with
  | self => exact .self _
  | descend h _ ih =>
    simp only [erase]
    exact .descend (List.mem_map.mpr ⟨_,h,rfl⟩) ih

theorem prune (f : Q → R) {t u : Tree d Q} (pr : t.Pruning u) :
    (erase f t).Pruning (erase f u) := by
  refine Tree.Pruning.rec (motive_1 := fun a b _ => (erase f a).Pruning (erase f b))
    (motive_2 := fun as' bs _ => Pointwise Tree.Pruning (as'.map (erase f)) (bs.map (erase f)))
    ?_ ?_ .nil (fun _ _ x y => .cons x y) pr
  · intro ts us τ z x y _ ih
    rw [erase,erase]
    exact .retain ih
  · intro a v b sub eq _ ih
    exact .skip (subtree f sub) (by simp [eq]) ih

end AckermannBVASS.Paint
