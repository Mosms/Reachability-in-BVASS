import Telescoping

namespace AckermannBVASS.Restrict
open Rows Rank Siblings
open Eliminate (dot swap dot_zero)

variable (T : Table D d q) (h : Effect d) (U : Nat)

def below (p : Fin q) (x : Vec d) :=
  ∃ r w, EffectWalk (Tail.edge T) p r w ∧ dot h (intVec x) + dot h (wordEffect w) ≤ (U : Int)

theorem top (le : dot h (intVec x) ≤ (U : Int)) : below T h U p x := by
  have z : wordEffect ([] : List (Effect d)) = fun _ => 0 := by funext i; simp [wordEffect]
  exact ⟨p,[],.nil,by rw [z,swap h (fun _ => 0),dot_zero,Int.add_zero]; exact le⟩

theorem child (e : Tail.edge T p r a) (eq : ∀ j, (z j : Int) = (x j : Int) + a j)
    (b : below T h U r z) : below T h U p x := by
  obtain ⟨t,w,path,le⟩ := b
  rw [show intVec z = addEffect (intVec x) a from funext eq,eval_add] at le
  exact ⟨t,a::w,.cons e path,by rw [wordEffect_cons,eval_add,← Int.add_assoc]; exact le⟩

variable (s : Fin m → Fin q) (v : Fin m → Int)
def Available :=
  ∀ p x, Reach (system T) p x → below T h U p x → ∃ i, s i = p ∧ v i = dot h (intVec x)

variable {T h U s v}

theorem forward (ok : Available T h U s v) (t : AtMost (roots T) k p x)
    (b : below T h U p x) : ∃ i, s i = p ∧ v i = dot h (intVec x) ∧
      AtMost (roots (table s v h T)) k i x := by
  induction t with
  | @start p x e =>
    obtain ⟨i,rfl,tag⟩ := ok p x (Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim) (.start e)) b
    rcases e with no | ⟨a,r,eq⟩
    · contradiction
    refine ⟨i,rfl,tag,.start (.inr ⟨a,(rule_spec ..).mpr ⟨by simp,r,?_⟩,eq⟩)⟩
    rw [tag,show intVec x = a from funext eq]
    simp [total]
  | up _ ih =>
    obtain ⟨i,e,f,t⟩ := ih b
    exact ⟨i,e,f,.up t⟩
  | @one p r a k x z e t eq ih =>
    obtain ⟨i,rfl,tag⟩ := ok r z (Rank.sound (fun _ _ h => h.elim) (.one e t eq)) b
    obtain ⟨j,rfl,val,u⟩ := ih (child T h U (.inl e) eq b)
    refine ⟨i,rfl,tag,.one ((rule_spec s v h T [j] i a).mpr ⟨by simp,e,?_⟩) u eq⟩
    rw [tag,show intVec z = addEffect (intVec x) a from funext eq,eval_add]
    simp [total,val]
  | @two p l r a k x y z e t u eq left right =>
    obtain ⟨i,rfl,tag⟩ := ok r z (Rank.sound (fun _ _ h => h.elim) (.two e t u eq)) b
    have hx := Rank.sound (fun _ _ h => h.elim) t
    have hy := Rank.sound (fun _ _ h => h.elim) u
    obtain ⟨j,rfl,val,t'⟩ := left (child T h U (.inr ⟨_,_,_,e,.start (.inl hy),rfl⟩)
      (fun j => by have := eq j; simp only [addEffect,intVec]; omega) b)
    obtain ⟨k',rfl,val',u'⟩ := right (child T h U (.inr ⟨_,_,_,e.symm,.start (.inl hx),rfl⟩)
      (fun j => by have := eq j; simp only [addEffect,intVec]; omega) b)
    refine ⟨i,rfl,tag,.two ((pair s v h T j k' i a).mpr ⟨e,?_⟩) t' u' eq⟩
    rw [tag,val,val',show intVec z = addEffect (addEffect (intVec x) (intVec y)) a from funext eq,
      eval_add,eval_add]

theorem lower_path
    (nonneg : ∀ p w, EffectWalk (Tail.edge T) p p w → 0 ≤ dot h (wordEffect w))
    (cost : Fin q → Fin q → Nat)
    (returns : ∀ r p, ∃ u, EffectWalk (Tail.edge T) r p u ∧ dot h (wordEffect u) ≤ (cost r p : Int))
    (t : EffectWalk (Tail.edge T) p r w) : -(cost r p : Int) ≤ dot h (wordEffect w) := by
  obtain ⟨u,path,le⟩ := returns r p
  have a := nonneg _ _ (t.append path)
  rw [wordEffect_append,eval_add] at a
  omega

end AckermannBVASS.Restrict
