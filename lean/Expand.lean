import ClosedSlices

namespace AckermannBVASS.Expand
open Rank Batch Marks Rows Siblings

variable {S : System (Fin q) d} {Z : Fin q → Vec d → Prop}

def represents (S : System (Fin q) d) (Z : Fin q → Vec d → Prop)
    (h : Nat) (c : Bool) (p : Fin q) (x : Vec d) :=
  ∃ t, t.root = (tag p c,x) ∧ Marked (annotated S (fun _ _ => False)) (grammar S Z) h t

theorem terminal (base : (grammar S (fun _ _ => False)).base p x) (c : Bool) (h : Nat) :
    represents S Z h c p x := by
  rcases base with free | ⟨e,⟨a,X,v,mem,ok,rfl⟩,eq⟩
  · contradiction
  · exact ⟨.node (liftRule [] a p c) v x [],rfl,.node
      (Tree.valid_node ⟨X,used (.inl mem) c,ok⟩ rfl
        (fun j => by simpa [liftRule,sumList,addEffect,intVec] using eq j) (by simp))
      (by simp) (by simp) (by simp)⟩

theorem single (e : (grammar S Z).unary p r a) (run : represents S Z h c p x)
    (eq : ∀ j, (y j : Int) = (x j : Int) + a j) : represents S Z h c r y := by
  obtain ⟨t,rt,mt⟩ := run
  obtain ⟨b,X,v,mem,ok,he⟩ := e
  refine ⟨.node (liftRule [p] b r c) v y [t],rfl,.node (Tree.valid_node
    ⟨X,used (.inl mem) c,ok⟩ (by simp [rt,liftRule,children]) ?_ (by simpa using valid mt))
    (by simpa using mt) (by simp [rt,liftRule]) ?_⟩
  · intro j
    have := eq j
    simp [he,addEffect,intVec] at this
    simp [rt,liftRule,sumList]
    omega
  · intro u hu _
    obtain rfl := List.mem_singleton.mp hu
    rw [rt]
    refine ⟨a,?_,funext eq⟩
    simp only [restricted,liftRule,state_tag]
    exact .inl ⟨b,X,v,mem,ok,he⟩

theorem fork (e : (grammar S Z).pair p s r a ∨ (grammar S Z).pair s p r a)
    (left : represents S Z h c p x) (right : represents S Z h false s y)
    (lo : c = false → AtMost (grammar S Z) h p x) (side : AtMost (grammar S Z) h s y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : represents S Z h c r z := by
  obtain ⟨t,rt,mt⟩ := left
  obtain ⟨u,ru,mu⟩ := right
  obtain ⟨b,X,v,mem,ok,he⟩ := oriented e
  have val := valid mt
  have val' := valid mu
  refine ⟨.node (liftRule [p,s] b r c) v z [t,u],rfl,.node (Tree.valid_node
    ⟨X,used (ps := [p,s]) mem c,ok⟩ (by simp [rt,ru,liftRule,children]) ?_
      (by simp [val,val'])) (by simp [mt,mu]) (by simp [rt,ru,liftRule]) ?_⟩
  · intro j
    have := eq j
    simp [he,addEffect,intVec] at this
    simp [rt,ru,liftRule,sumList]
    omega
  · intro w hw flag
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl
    · rw [rt]
      refine ⟨addEffect a (intVec y),?_,funext fun j => ?_⟩
      · simp only [restricted,liftRule,state_tag]
        exact .inr ⟨s,a,y,e,side,rfl⟩
      · have := eq j
        simp only [addEffect,intVec]
        omega
    · rw [ru]
      simp [ru,liftRule] at flag
      refine ⟨addEffect a (intVec x),?_,funext fun j => ?_⟩
      · simp only [restricted,liftRule,state_tag]
        exact .inr ⟨p,a,x,e.symm,lo flag,rfl⟩
      · have := eq j
        simp only [addEffect,intVec]
        omega


variable {T : Table D d q}

theorem full (t : Zone.Entire T Z p x) (h : Nat) (c : Bool) :
    represents (system T) Z h c p x ∧ AtMost (grammar (system T) Z) h p x := by
  induction t generalizing c with
  | cut e => contradiction
  | start z base => exact ⟨terminal base c _,AtMost.weaken (.start (.inl z)) (Nat.zero_le _)⟩
  | one z e _ eq ih => exact ⟨single e (ih c).1 eq,AtMost.weaken (.start (.inl z)) (Nat.zero_le _)⟩
  | two z e _ _ eq l r =>
    exact ⟨fork e (l c).1 (r false).1 (fun _ => (l c).2) (r false).2 eq,
      AtMost.weaken (.start (.inl z)) (Nat.zero_le _)⟩

theorem mark (stable : Zone.Stable T Z) (run : AtMost (grammar (system T) Z) k p x)
    (le : k ≤ h+1) (lo : c = false → k ≤ h) : represents (system T) Z h c p x := by
  induction run generalizing c with
  | start base =>
    rcases base with f | a
    · exact (full (stable _ _ f) h c).1
    · exact terminal (.inr a) c _
  | up _ ih => exact ih (by omega) (fun e => by have := lo e; omega)
  | one e _ eq ih => exact single e (ih le lo) eq
  | two e t u eq ih il =>
    exact fork e (ih le lo) (il (by omega) (fun _ => by omega))
      (fun hc => t.weaken (lo hc)) (u.weaken (by omega)) eq

end AckermannBVASS.Expand
