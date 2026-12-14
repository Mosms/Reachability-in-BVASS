import Postorder

namespace AckermannBVASS.Batch

def blank (d : Nat) := intVec (zero d)

def raw (a : Effect d) (z : Vec d) (w : List (Effect d)) : Segment d :=
  ⟨addEffect a (intVec z),zero d,w⟩

inductive Layout (E : Q → Q → Effect d → Prop) : Tree d Q → List (Segment d) → Prop where
  | node : Pointwise (Layout E) ts ls → EffectWalk E τ.target τ.target w →
      Layout E (.node τ z y ts) (ls.flatten ++ [raw τ.update z w])

theorem full_append (u v : List (Segment d)) : full (u++v) = full u ++ full v := by
  simp [full]

theorem full_raw (a : Effect d) (z : Vec d) (w : List (Effect d)) :
    full [raw a z w] = addEffect a (intVec z) :: w := by
  have e : addEffect (addEffect a (intVec z)) (intVec (zero d)) = addEffect a (intVec z) :=
    funext fun j => by simp [intVec,addEffect,zero]
  simp [full,raw,e]

theorem stack {x y : Vec d} (h : Trace (blank d) u (intVec x))
    (g : Trace (blank d) v (intVec y)) :
    Trace (blank d) (u++v) (intVec (add x y)) := by
  have t := g.translate (b := intVec x) (fun _ => Int.natCast_nonneg _)
  have e : addEffect (blank d) (intVec x) = intVec x := by
    funext j; simp [blank,intVec,addEffect,zero]
  have f : addEffect (intVec y) (intVec x) = intVec (add x y) := by
    funext j; simp [intVec,addEffect,add,Int.add_comm]
  rw [e,f] at t
  exact h.append t

theorem rootStep {a : Effect d} {z : Vec d} {xs : List (Vec d)} {y : Vec d}
    (h : equation a z xs y) : Trace (intVec (sumList xs)) [addEffect a (intVec z)] (intVec y) := by
  have eq : addEffect (intVec (sumList xs)) (addEffect a (intVec z)) = intVec y := by
    funext j
    have := h j
    simp only [addEffect,intVec]
    omega
  apply Trace.cons (fun _ => Int.natCast_nonneg _)
  change Trace (addEffect (intVec (sumList xs)) (addEffect a (intVec z))) [] _
  rw [eq]
  exact .nil (fun _ => Int.natCast_nonneg _)

theorem layout_with {S : System Q d} {t u : Tree d Q}
    (K : Tree d Q → Prop) (E : Q → Q → Effect d → Prop)
    (validity : ∀ a, K a → a.Valid S)
    (child : ∀ τ z x ts, K (.node τ z x ts) → ∀ a ∈ ts, K a)
    (skip : ∀ a v : Tree d Q, a.Subtree v → a.root.1 = v.root.1 → K v →
      Executes E a.root.1 a.root.1 a.root.2 v.root.2)
    (pr : t.Pruning u) (valid : K t) :
    ∃ L, Layout E u L ∧ Trace (blank d) (full L) (intVec t.root.2) := by
  let tree := fun a b : Tree d Q => K a → ∃ L, Layout E b L ∧
    Trace (blank d) (full L) (intVec a.root.2)
  let forest := fun as' bs : List (Tree d Q) => (∀ a ∈ as', K a) →
    ∃ ls, Pointwise (Layout E) bs ls ∧
      Trace (blank d) (full ls.flatten) (intVec (sumList (as'.map (fun a => a.root.2))))
  refine Tree.Pruning.rec (motive_1 := fun a b _ => tree a b)
    (motive_2 := fun as' bs _ => forest as' bs) ?_ ?_ ?_ ?_ pr valid
  · intro ts us τ z x y _ ih hv
    obtain ⟨ls,shape,tr⟩ := ih (child _ _ _ _ hv)
    replace hv := validity _ hv
    rw [Tree.Valid] at hv
    refine ⟨_,.node shape .nil,?_⟩
    rw [full_append,full_raw]
    exact tr.append (rootStep hv.2.2.1)
  · intro a v b sub state _ ih vv
    have validA : K a := by
      clear state ih
      induction sub with
      | self => exact vv
      | descend h _ step => exact step (child _ _ _ _ vv _ h)
    obtain ⟨L,shape,tr⟩ := ih validA
    obtain ⟨w,walk,run⟩ := skip a v sub state vv
    rename_i pr'
    have same := pr'.state
    rw [same] at walk
    cases shape with
    | @node ts ls τ l z y kids loop =>
      refine ⟨_,.node kids (loop.append walk),?_⟩
      rw [full_append,full_raw] at tr ⊢
      rw [← List.cons_append,← List.append_assoc]
      exact tr.append run
  · intro _
    have eq : sumList ([] : List (Vec d)) = zero d := by funext j; simp [sumList,zero]
    refine ⟨[],.nil,?_⟩
    simp only [List.map_nil,eq]
    exact .nil (fun _ => Int.natCast_nonneg _)
  · intro x y xs ys _ _ one rest hx
    obtain ⟨L,shape,tr⟩ := one (hx _ List.mem_cons_self)
    obtain ⟨ls,kids,tail⟩ := rest (fun a h => hx a (List.mem_cons_of_mem _ h))
    refine ⟨L::ls,.cons shape kids,?_⟩
    rw [List.flatten_cons,full_append,List.map_cons,sumList_cons]
    exact stack tr tail

theorem layout {S : System Q d} {t u : Tree d Q} (pr : t.Pruning u) (valid : t.Valid S) :
    ∃ L, Layout (SpineEdge S) u L ∧ Trace (blank d) (full L) (intVec t.root.2) := by
  apply layout_with (fun a => a.Valid S) _ (fun _ h => h)
    (fun _ _ _ _ h _ mem => Tree.valid_child h mem) _ pr valid
  intro a v sub state hv
  have ctx := sub.context hv
  rw [← state] at ctx
  exact Context.executes_iff.mp ctx

end AckermannBVASS.Batch
