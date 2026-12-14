import Marks

namespace AckermannBVASS.Marks
open Rank Batch

def children (c : Bool) : List (Fin q) → List (Fin (q+q))
  | [] => []
  | p::ps => tag p c :: ps.map (fun u => tag u false)

def liftRule (ps : List (Fin q)) (a : Effect d) (p : Fin q) (c : Bool) :
    Transition (Fin (q+q)) d := ⟨children c ps,a,tag p c⟩

def annotated (S : System (Fin q) d) (Z : Fin q → Vec d → Prop) : System (Fin (q+q)) d :=
  ⟨[true,false].flatMap fun c =>
    ((List.finRange q).map fun p => (liftRule [] (fun _ => 0) p c,Z p)) ++
    S.rules.flatMap fun t => [(liftRule t.1.children t.1.update t.1.target c,t.2),
      (liftRule t.1.children.reverse t.1.update t.1.target c,t.2)]⟩

variable {S : System (Fin q) d} {Z : Fin q → Vec d → Prop}

theorem neg (loss : maxNegative (S := S) W) :
    maxNegative (S := annotated S Z) W := by
  intro t ht j
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp ht
  rcases List.mem_append.mp h with m | m
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
    simp [liftRule]
  · obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl <;> exact loss u hu j

theorem used {ps : List (Fin q)} {X : Vec d → Prop}
    (mem : (Transition.mk ps a p,X) ∈ S.rules ∨
      (Transition.mk ps.reverse a p,X) ∈ S.rules) (c : Bool) :
    (liftRule ps a p c,X) ∈ (annotated S Z).rules := by
  refine List.mem_flatMap.mpr ⟨c,by cases c <;> simp,List.mem_append_right _ ?_⟩
  rcases mem with m | m
  · exact List.mem_flatMap.mpr ⟨_,m,List.mem_cons_self⟩
  · exact List.mem_flatMap.mpr ⟨_,m,List.mem_cons_of_mem _ (by simp)⟩

def represents (S : System (Fin q) d) (Z : Fin q → Vec d → Prop)
    (h : Nat) (c : Bool) (p : Fin q) (x : Vec d) :=
  ∃ t, t.root = (tag p c,x) ∧ Marked (annotated S Z) (grammar S Z) h t

theorem terminal (base : (grammar S Z).base p x) (c : Bool) (h : Nat) :
    represents S Z h c p x := by
  rcases base with free | ⟨e,⟨a,X,v,mem,ok,rfl⟩,eq⟩
  · refine ⟨.node (liftRule [] (fun _ => 0) p c) x x [],rfl,
      .node (Tree.valid_node ⟨Z p,?_,free⟩ rfl (fun j => by simp [liftRule,sumList])
        (by simp)) (by simp) (by simp) (by simp)⟩
    exact List.mem_flatMap.mpr ⟨c,by cases c <;> simp,List.mem_append_left _
      (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩)⟩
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

theorem oriented (e : (grammar S Z).pair p s r a ∨ (grammar S Z).pair s p r a) :
    ∃ b X v, ((Transition.mk [p,s] b r,X) ∈ S.rules ∨ (Transition.mk [s,p] b r,X) ∈ S.rules) ∧
      X v ∧ a = addEffect b (intVec v) := by
  rcases e with ⟨b,X,v,m,o,k⟩ | ⟨b,X,v,m,o,k⟩
  · exact ⟨b,X,v,.inl m,o,k⟩
  · exact ⟨b,X,v,.inr m,o,k⟩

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

theorem mark (run : AtMost (grammar S Z) k p x) (le : k ≤ h+1)
    (lo : c = false → k ≤ h) : represents S Z h c p x := by
  induction run generalizing c with
  | start base => exact terminal base c _
  | up _ ih => exact ih (by omega) (fun e => by have := lo e; omega)
  | one e _ eq ih => exact single e (ih le lo) eq
  | two e t u eq ih il =>
    exact fork e (ih le lo) (il (by omega) (fun _ => by omega))
      (fun hc => t.weaken (lo hc)) (u.weaken (by omega)) eq

theorem pruned (run : AtMost (grammar S Z) k p x) (le : k ≤ h+1)
    (pos : 1 ≤ W) (loss : maxNegative (S := S) W) :
    ∃ u L, u.root.1 = tag p true ∧ u.Valid (annotated S Z) ∧
      u.height ≤ cutoff d (q+q) W (norm (zero d)) ∧
      Layout (restricted (grammar S Z) h) u L ∧ Trace (blank d) (full L) (intVec x) := by
  obtain ⟨t,rt,mt⟩ := mark run le (c := true) (by simp)
  obtain ⟨u,pr,vu,_,bound⟩ := pruning_bound d (q+q) _ W pos (neg loss) t (zero d)
    (valid mt) (fun _ => Nat.zero_le _)
  obtain ⟨L,shape,tr⟩ := marked_layout pr mt
  rw [rt] at tr
  exact ⟨u,L,pr.state.symm.trans (by rw [rt]),vu,bound,shape,tr⟩

end AckermannBVASS.Marks
