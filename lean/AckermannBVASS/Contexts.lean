import AckermannBVASS.Demands

namespace AckermannBVASS

namespace Tree

theorem valid_node {S : System Q d} {τ : Transition Q d} {z x : Vec d}
    {ts : List (Tree d Q)} (h : (∃ X, (τ,X) ∈ S.rules ∧ X z))
    (states : ts.map (fun u => u.root.1) = τ.children)
    (app : equation τ.update z (ts.map (fun u => u.root.2)) x)
    (side : ∀ u ∈ ts, u.Valid S) : (.node τ z x ts : Tree d Q).Valid S := by
  rw [Valid]
  exact ⟨h,states,app,side⟩

end Tree

def spineEffect (τ : Transition Q d) (z : Vec d) (sides : List (Tree d Q)) : Effect d :=
  fun j => τ.update j + (z j : Int) + (sumList (sides.map (fun t => t.root.2)) j : Int)

/-- A spine edge retains all actual side trees and the label value. -/
def SpineEdge (S : System Q d) (p q : Q) (e : Effect d) : Prop :=
  ∃ τ : Transition Q d, ∃ X z, ∃ before after : List (Tree d Q),
    (τ,X) ∈ S.rules ∧ X z ∧ τ.target = q ∧
    τ.children = before.map (fun t => t.root.1) ++ p :: after.map (fun t => t.root.1) ∧
    (∀ t ∈ before ++ after, t.Valid S) ∧ e = spineEffect τ z (before++after)

inductive Context (S : System Q d) : Q → Vec d → Q → Vec d → Prop where
  | hole : Context S p x p x
  | cons : SpineEdge S p q e → (∀ j, (y j : Int) = (x j : Int) + e j) →
    Context S q y r z → Context S p x r z

theorem sumList_append (L R : List (Vec d)) :
    sumList (L++R) = add (sumList L) (sumList R) := by
  funext j
  simp [sumList,add,List.sum_append]

theorem SpineEdge.plug {S : System Q d} {p q : Q} {e : Effect d} {x y : Vec d}
    (edge : SpineEdge S p q e) (guard : ∀ j, (y j : Int) = (x j : Int) + e j)
    (below : Reach S p x) : Reach S q y := by
  obtain ⟨τ,X,z,L,R,rule,label,target,states,sides,rfl⟩ := edge
  obtain ⟨t,hroot,ht⟩ := below
  refine ⟨.node τ z y (L++t::R), ?_,?_⟩
  · simp [Tree.root,target]
  · apply Tree.valid_node ⟨X,rule,label⟩
    · simp [states,hroot]
    · intro j
      have hj := guard j
      simp only [spineEffect,List.map_append,sumList_append,List.map_cons,sumList_cons,add] at hj ⊢
      have eq : t.root.2 = x := congrArg Prod.snd hroot
      rw [eq]
      omega
    · intro u hu
      rcases List.mem_append.mp hu with hL | hR
      · exact sides u (List.mem_append_left _ hL)
      · rcases List.mem_cons.mp hR with rfl | hR
        · exact ht
        · exact sides u (List.mem_append_right _ hR)

theorem Context.plug {S : System Q d} (ctx : Context S p x q y) (below : Reach S p x) :
    Reach S q y := by
  induction ctx with
  | hole => exact below
  | cons edge guard _ ih => exact ih (edge.plug guard below)

theorem Context.translate {S : System Q d} (ctx : Context S p x q y) (extra : Vec d) :
    Context S p (add x extra) q (add y extra) := by
  induction ctx with
  | hole => exact .hole
  | cons edge guard _ ih =>
    refine .cons edge (fun j => ?_) ih
    have hj := guard j
    simp only [add]
    omega

theorem Context.trans {S : System Q d} (a : Context S p x q y) (b : Context S q y r z) :
    Context S p x r z := by
  induction a with
  | hole => exact b
  | cons edge guard _ ih => exact .cons edge guard (ih b)

def Covered (U : Q → Vec d → Prop) (t : Tree d Q) : Prop := U t.root.1 t.root.2

/-- The simultaneous search needs only a test on runs whose children are
    already covered. This is the minimal-counterexample step of §7.4. -/
theorem covered_of_local {S : System Q d} {U : Q → Vec d → Prop}
    (localComplete : ∀ τ z x ts, (.node τ z x ts : Tree d Q).Valid S →
      (∀ t ∈ ts, Covered U t) → U τ.target x)
    (t : Tree d Q) (valid : t.Valid S) : Covered U t := by
  cases t with
  | node τ z x ts =>
    apply localComplete τ z x ts valid
    intro u hu
    exact covered_of_local localComplete u (Tree.valid_child valid hu)
termination_by sizeOf t
decreasing_by
  have hs := List.sizeOf_lt_of_mem hu
  simp_all
  omega

theorem reach_covered {S : System Q d} {U : Q → Vec d → Prop}
    (localComplete : ∀ τ z x ts, (.node τ z x ts : Tree d Q).Valid S →
      (∀ t ∈ ts, Covered U t) → U τ.target x)
    (hr : Reach S q x) : U q x := by
  obtain ⟨t,root,valid⟩ := hr
  simpa [Covered,root] using covered_of_local localComplete t valid

end AckermannBVASS
