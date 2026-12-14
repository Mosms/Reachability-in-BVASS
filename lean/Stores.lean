import Separated

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations Invariant

structure Key (q n : Nat) where
  state : Fin q
  val : Vec n
  cut : Bool

def keys (q n H : Nat) : List (Key q n) :=
  ((List.finRange q).map fun p => ⟨p,zero n,true⟩) ++
  ((box q n H).map fun z => ⟨z.1,z.2,false⟩)

theorem key_spec (k : Key q n) : k ∈ keys q n H ↔
    (k.cut = true ∧ k.val = zero n) ∨ (k.cut = false ∧ ∀ j, k.val j ≤ H) := by
  rcases k with ⟨p,v,b⟩
  simp only [keys,List.mem_append,List.mem_map,List.mem_finRange,true_and,Key.mk.injEq,box_mem]
  constructor
  · rintro (⟨_,_,h,e⟩ | ⟨_,le,_,h,e⟩)
    · exact .inl ⟨e.symm,h.symm⟩
    · exact .inr ⟨e.symm,h ▸ le⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,h⟩)
    · exact .inl ⟨p,rfl,rfl,rfl⟩
    · exact .inr ⟨(p,v),h,rfl,rfl,rfl⟩

def guard (sel : Fin n → Fin d) (t : Vec n) (a : Effect d) (s : Vec n)
    (F : Form D d) : Form D d :=
  F.join (Form.trivial D 0) (zeros fun j =>
    (coord ((sel j).castAdd 0)).add (.const _ (a (sel j) + s j - t j))) (Fin.castAdd 0)

theorem guard_spec (sel : Fin n → Fin d) (t : Vec n) (a : Effect d) (s : Vec n)
    (F : Form D d) (x : Vec d) :
    (guard sel t a s F).atVec x ↔ F.atVec x ∧
    ∀ j, (t j : Int) = (s j : Int) + (a (sel j) + x (sel j)) := by
  rw [guard,Form.join_spec]
  simp only [Form.trivial_ok,and_true,zeros_iff,AffineTerm.value_add,coord_eval,
    AffineTerm.value_const,pack_l]
  constructor
  · rintro ⟨u,w,h,eq,rfl⟩
    rw [show project (Fin.castAdd 0) (pack u w) = u from funext fun _ => pack_l ..]
    exact ⟨h,fun j => by have := eq j; omega⟩
  · rintro ⟨h,eq⟩
    exact ⟨x,zero 0,h,fun j => by have := eq j; omega,funext fun _ => (pack_l ..).symm⟩

variable (K : Fin m → Key q n) (E : Sets D d q)

def offset (i : Fin m) :=
  if (K i).cut then E (K i).state else point D (zero d)

def attach : List (Fin m) → Form D d → Form D d
  | [],F => F
  | i::is,F => (attach is F).post ((offset K E i).action (fun _ => 0))

def Adds : List (Fin m) → Effect d → Effect d → Prop
  | [],a,b => b = a
  | i::is,a,b => ∃ v c, (offset K E i).atVec v ∧ Adds is a c ∧
      ∀ j, b j = c j + v j

theorem attach_spec (is : List (Fin m)) (F : Form D d) (a b : Effect d) :
    (∃ w, (attach K E is F).atVec w ∧ b = addEffect a (intVec w)) ↔
    ∃ v, F.atVec v ∧ Adds K E is (addEffect a (intVec v)) b := by
  induction is generalizing b with
  | nil => simp [attach,Adds]
  | cons i is ih =>
    simp only [attach,Form.post_spec,Form.action_spec,Adds]
    constructor
    · rintro ⟨w,⟨u,hu,v,hv,eq⟩,rfl⟩
      obtain ⟨l,hl,ok⟩ := (ih _).mp ⟨u,hu,rfl⟩
      refine ⟨l,hl,v,_,hv,ok,fun j => ?_⟩
      have := eq j
      dsimp at this
      simp only [addEffect,intVec]
      omega
    · rintro ⟨l,hl,v,c,hv,ok,eq⟩
      obtain ⟨u,hu,rfl⟩ := (ih c).mpr ⟨l,hl,ok⟩
      refine ⟨add u v,⟨u,hu,v,hv,fun j => by simp [add]⟩,?_⟩
      funext j
      simpa [addEffect,intVec,add,Int.add_assoc] using eq j

end AckermannBVASS.Store
