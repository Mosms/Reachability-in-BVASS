import Semantic
namespace AckermannBVASS.Store
open Rows Rank Siblings Trees Relations
variable {K : Fin m → Key q n} {E : Sets D d q} {sel : Fin n → Fin d} {T : Table D d q}
    {allow : Fin q → Vec n → Prop}
local notation "U" => table K E sel T

theorem noncut {is : List (Fin m)} (h : rule (system U) (p::is) r b) :
    (K r).cut = false := by
  cases c : (K r).cut with
  | false => rfl
  | true => have := ((ghost K E sel T c ..).mp h).1; contradiction

theorem step (ok : Legal K allow)
    (safe : ∀ p x, stop E p x → Reach (system T) p x)
    (src : (K p).cut = false) (e : Tail.edge U p r a) :
    (K r).cut = false ∧ Tail.edge T (K p).state (K r).state a ∧
    ∀ j, ((K r).val j : Int) = (K p).val j + a (sel j) := by
  have off {v} (h : (offset K E p).atVec v) : v = zero d := by
    simp only [offset,src,Bool.false_eq_true,ite_false,point_spec] at h
    exact h
  rcases e with u | ⟨l,b,y,slot,side,rfl⟩
  · have c := noncut u
    obtain ⟨_,fit,b,hb,v,w,hv,he,h⟩ := (live K E sel T c ..).mp u
    change w = b at he
    subst w
    have same : a = b := funext fun j => by simpa [off hv,zero] using h j
    subst b
    exact ⟨c,.inl hb,by simpa [Fits,value,sumList] using fit⟩
  have hy := back ok (K := K) (E := E) (sel := sel) (T := T)
    (Rank.sound (fun _ _ h => h) side)
  have aux {v} (hv : (offset K E l).atVec v) {b' : Effect d}
      (hb : rule (system T) [(K p).state,(K l).state] (K r).state b' ∨
        rule (system T) [(K l).state,(K p).state] (K r).state b')
      (same : ∀ j, b j = b' j + v j) :
      Tail.edge T (K p).state (K r).state (addEffect b (intVec y)) := by
    refine .inr ⟨_,_,_,hb,.start (.inl ((recover hy hv).sound safe)),?_⟩
    funext j
    simp only [addEffect,intVec,add,same,Int.natCast_add]
    omega
  rcases slot with h | h
  · have c := noncut h
    obtain ⟨_,fit,t,ht,v,w,hv,⟨z,b',hz,he,g⟩,f⟩ := (live K E sel T c ..).mp h
    change b' = t at he
    subst b'
    refine ⟨c,aux hz (.inl ht) (fun j => by simpa [off hv,zero,g] using f j),?_⟩
    intro j
    have := fit j
    simp only [value,sumList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,← hy.1,project,addEffect,intVec,Int.natCast_add] at this ⊢
    omega
  · have c := noncut h
    obtain ⟨_,fit,t,ht,v,w,hv,⟨z,b',hz,he,g⟩,f⟩ := (live K E sel T c ..).mp h
    change b' = t at he
    subst b'
    refine ⟨c,aux hv (.inr ht) (fun j => by simpa [g,off hz,zero] using f j),?_⟩
    intro j
    have := fit j
    simp only [value,sumList,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Nat.add_zero,← hy.1,project,addEffect,intVec,Int.natCast_add] at this ⊢
    omega

theorem walk (ok : Legal K allow)
    (safe : ∀ p x, stop E p x → Reach (system T) p x)
    (path : EffectWalk (Tail.edge U) p r w) :
    (w ≠ [] → (K r).cut = false) ∧ ((K p).cut = false →
    EffectWalk (Tail.edge T) (K p).state (K r).state w ∧
    ∀ j, ((K r).val j : Int) = (K p).val j + wordEffect w (sel j)) := by
  induction path with
  | nil => exact ⟨by simp,fun _ => ⟨.nil,by simp [wordEffect]⟩⟩
  | cons e path ih =>
    constructor
    · intro _
      cases path with
      | nil =>
        rcases e with u | ⟨_,_,_,u | u,_,_⟩ <;> exact noncut u
      | cons => exact ih.1 (by simp)
    · intro src
      obtain ⟨c,h,eq⟩ := step ok safe src e
      obtain ⟨u,g⟩ := ih.2 c
      exact ⟨.cons h u,fun j => by rw [g,eq,wordEffect_cons]; simp [addEffect,Int.add_assoc]⟩

theorem closed (ok : Legal K allow)
    (safe : ∀ p x, stop E p x → Reach (system T) p x)
    (path : EffectWalk (Tail.edge U) p p w) :
    EffectWalk (Tail.edge T) (K p).state (K p).state w ∧ ∀ j, wordEffect w (sel j) = 0 := by
  by_cases e : w = []
  · subst w; exact ⟨.nil,by simp [wordEffect]⟩
  have h := walk ok safe path
  obtain ⟨u,g⟩ := h.2 (h.1 e)
  exact ⟨u,fun j => by have := g j; omega⟩
end AckermannBVASS.Store
