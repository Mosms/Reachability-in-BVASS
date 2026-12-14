import Annotated

namespace AckermannBVASS.Marks
open Rank Batch

def order : Run q d → List (Fin q)
  | .node τ _ _ ts => ts.flatMap order ++ [state τ.target]
termination_by t => t.weight
decreasing_by exact Tree.child_size_lt ‹_ ∈ _›

theorem chain {R : α → β → Prop} (u : Pointwise R xs ys) (v : Pointwise R as' bs) :
    Pointwise R (xs++as') (ys++bs) := by
  induction u with
  | nil => exact v
  | cons h _ ih => exact .cons h ih

variable {G : Grammar (Fin q) d}

theorem project_walk {p r : Fin (q+q)} (w : EffectWalk (restricted G h) p r u) :
    EffectWalk (edge G h) (state p) (state r) u := by
  induction w with
  | nil => exact .nil
  | cons a _ ih => exact .cons a ih

def Aligned (G : Grammar (Fin q) d) (h : Nat) (ss : List (Fin q)) (L : List (Segment d)) :=
  Pointwise (fun p w => EffectWalk (edge G h) p p w) ss (columns L)

theorem align {u : Run q d} (shape : Layout (restricted G h) u L) :
    Aligned G h (order u) L := by
  refine Layout.rec (motive_1 := fun t l _ => Aligned G h (order t) l)
    (motive_2 := fun ts ls _ => Aligned G h (ts.flatMap order) ls.flatten)
    ?_ ?_ ?_ shape
  · intro ts ls τ w z y kids walk ih
    rw [order]
    unfold Aligned columns
    rw [List.map_append]
    exact chain ih (.cons (project_walk walk) .nil)
  · exact .nil
  · intro a b xs ys _ _ ih rest
    simp only [Aligned,columns,List.flatMap_cons,List.flatten_cons,List.map_append]
    exact chain ih rest

theorem visit {p : Fin q} (ports : List (PortVisit (edge G 0) p))
    (a : Pointwise (fun s w => EffectWalk (edge G h) s s w) ss ws)
    (eq : ss = ports.map PortVisit.state) (le : h ≤ k) :
    PortVisit.accommodates (portsAt ports k) ws := by
  induction a generalizing ports with
  | nil =>
    simp at eq
    subst ports
    exact .nil
  | cons walk _ ih =>
    cases ports with
    | nil => contradiction
    | cons t ts =>
      obtain ⟨e,rest⟩ := List.cons.inj eq
      rw [e] at walk
      exact .cons (Batch.raise le walk) (ih ts rest)

theorem from_layout {p : Fin q} {b s : Vec d} {u : Run q d}
    (R : Record G p b s) (shape : Layout (restricted G (h-1)) u L)
    (trace : Trace (blank d) (full L) (intVec y))
    (ports : order u = R.ports.map PortVisit.state)
    (labels : Matches R.sites L fixed)
    (amount : ∀ j, wordEffect fixed j = (b j : Int) + (s j : Int) + R.eta j)
    (bound : wordMagnitude fixed ≤ R.A)
    (inside : dominates y (add b s)) : R.represents h y :=
  of_trace ⟨fixed,labels,amount,bound,inside,
    fun _ hk => visit R.ports (align shape) ports (by omega)⟩ trace

end AckermannBVASS.Marks
