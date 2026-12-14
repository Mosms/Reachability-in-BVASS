import Resolve

namespace AckermannBVASS.Tail
open Rows Rank Siblings

def edge (T : Table D d q) :=
  Batch.edge (grammar (system T) (Reach (system T))) 0

def mask (sel : Fin n → Fin d) (a : Effect d) : Effect n := fun j => a (sel j)

theorem sum_mask (sel : Fin n → Fin d) (u : List (Effect d)) (j : Fin n) :
    wordEffect (u.map (mask sel)) j = wordEffect u (sel j) := by
  simp [wordEffect,mask,Function.comp_def]

variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n}

theorem snoc {p r s : Fin q} {a : Effect d} {x y z : Vec n}
    {u : List (Effect d)} (path : EffectWalk (edge T) p r u)
    (tr : Trace (intVec x) (u.map (mask sel)) (intVec y)) (e : edge T r s a)
    (eq : ∀ j, (z j : Int) = (y j : Int) + a (sel j)) :
    EffectWalk (edge T) p s (u ++ [a]) ∧
    Trace (intVec x) ((u ++ [a]).map (mask sel)) (intVec z) := by
  refine ⟨path.append (.cons e .nil),?_⟩
  rw [List.map_append]
  apply tr.append
  have h : addEffect (intVec y) (mask sel a) = intVec z := funext fun j => (eq j).symm
  exact .cons (fun _ => Int.natCast_nonneg _) (by rw [h]; exact .nil (fun _ => Int.natCast_nonneg _))

theorem actual_path (h : Actual sel T b p z) :
    ∃ r x u, dominates x b ∧ EffectWalk (edge T) r p u ∧
      Trace (intVec x) (u.map (mask sel)) (intVec z) := by
  induction h with
  | hit le => exact ⟨_,_,[],le,.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
  | single e eq _ ih =>
    obtain ⟨r,x,u,le,path,tr⟩ := ih
    exact ⟨r,x,_,le,snoc path tr (.inl e) (fun j => by have := eq j; omega)⟩
  | pair e run eq _ ih =>
    obtain ⟨r,x,u,le,path,tr⟩ := ih
    refine ⟨r,x,_,le,snoc path tr (.inr ⟨_,_,_,e,.start (.inl run),rfl⟩) ?_⟩
    intro j
    simp only [addEffect,intVec]
    have := eq j
    omega

def Return (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) (p : Fin q) :=
  ∀ r x, dominates x b → ∀ B : Nat, ∃ y u, (∀ j, B ≤ y j) ∧
    EffectWalk (edge T) p r u ∧ Trace (intVec y) (u.map (mask sel)) (intVec x)

theorem closed (pump : Return sel T b p) (h : Actual sel T b p z) (B : Nat) :
    ∃ y u, (∀ j, B ≤ y j) ∧ EffectWalk (edge T) p p u ∧
      Trace (intVec y) (u.map (mask sel)) (intVec z) := by
  obtain ⟨r,x,v,le,path,tr⟩ := actual_path h
  obtain ⟨y,u,hi,back,t⟩ := pump r x le B
  exact ⟨y,u++v,hi,back.append path,by rw [List.map_append]; exact t.append tr⟩

theorem extend (run : Reach (system T) p x) (path : Executes (edge T) p r x y) :
    Reach (system T) r y :=
  Rank.sound (Z := Reach (system T)) (fun _ _ h => h)
    (Batch.append (.up (.start (.inl run))) path)

end AckermannBVASS.Tail
