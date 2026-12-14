import Restriction

namespace AckermannBVASS.Restrict
open Rows Rank Siblings
open Eliminate (dot dot_add swap dot_zero)

variable (s : Fin m → Fin q) (v : Fin m → Int) (h : Effect d) (T : Table D d q)
local notation "U" => table s v h T

theorem pair (p l r : Fin m) (a : Effect d) :
    (rule (system U) [p,l] r a ∨ rule (system U) [l,p] r a) ↔
    (rule (system T) [s p,s l] (s r) a ∨ rule (system T) [s l,s p] (s r) a) ∧
    v r = v p + v l + dot h a := by
  simp only [rule_spec,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Int.add_comm (v l) (v p)]
  simp [or_and_right]

theorem eval_add (a b : Effect d) :
    dot h (addEffect a b) = dot h a + dot h b := by
  rw [swap h,dot_add,swap a,swap b]

theorem back (run : Reach (system U) p x) :
    Reach (system T) (s p) x ∧ dot h (intVec x) = v p := by
  obtain ⟨k,t⟩ := bounded_rank (binary s v h T) (fun _ _ => False) run
  clear run
  suffices AtMost (roots T) k (s p) x ∧ dot h (intVec x) = v p from
    ⟨Rank.sound (fun _ _ h => h.elim) this.1,this.2⟩
  induction t with
  | start e =>
    rcases e with no | ⟨a,h,eq⟩
    · contradiction
    obtain ⟨_,ha,tag⟩ := (rule_spec ..).mp h
    exact ⟨.start (.inr ⟨a,ha,eq⟩),by rw [show intVec _ = a from funext eq]; simpa [total] using tag.symm⟩
  | up _ ih => exact ⟨.up ih.1,ih.2⟩
  | @one p r a k x z e _ eq ih =>
    obtain ⟨_,ha,tag⟩ := (rule_spec ..).mp e
    refine ⟨.one ha ih.1 eq,?_⟩
    rw [show intVec z = addEffect (intVec x) a from funext eq,eval_add,ih.2]
    simpa [total] using tag.symm
  | @two p l r a k x y z e _ _ eq left right =>
    obtain ⟨ha,tag⟩ := (pair s v h T ..).mp e
    refine ⟨.two ha left.1 right.1 eq,?_⟩
    rw [show intVec z = addEffect (addEffect (intVec x) (intVec y)) a from funext eq,
      eval_add,eval_add,left.2,right.2,tag]

theorem step (e : Tail.edge U p r a) :
    Tail.edge T (s p) (s r) a ∧ v r = v p + dot h a := by
  rcases e with unary | ⟨l,b,y,slot,side,rfl⟩
  · obtain ⟨_,u,eq⟩ := (rule_spec ..).mp unary
    exact ⟨.inl u,by simpa [total] using eq⟩
  obtain ⟨u,eq⟩ := (pair s v h T ..).mp slot
  obtain ⟨run,tag⟩ := back s v h T (Rank.sound (fun _ _ h => h) side)
  exact ⟨.inr ⟨_,_,_,u,.start (.inl run),rfl⟩,by rw [eval_add,tag]; omega⟩

theorem walk (path : EffectWalk (Tail.edge U) p r w) :
    EffectWalk (Tail.edge T) (s p) (s r) w ∧ v r = v p + dot h (wordEffect w) := by
  induction path with
  | nil =>
    refine ⟨.nil,?_⟩
    have zero : wordEffect ([] : List (Effect d)) = fun _ => 0 := by funext j; simp [wordEffect]
    rw [zero,swap,dot_zero,Int.add_zero]
  | cons e _ ih =>
    obtain ⟨u,eq⟩ := step s v h T e
    exact ⟨.cons u ih.1,by rw [wordEffect_cons,eval_add,ih.2,eq,Int.add_assoc]⟩

theorem closed (path : EffectWalk (Tail.edge U) p p w) :
    EffectWalk (Tail.edge T) (s p) (s p) w ∧ dot h (wordEffect w) = 0 := by
  obtain ⟨t,eq⟩ := walk s v h T path
  exact ⟨t,by omega⟩

end AckermannBVASS.Restrict
