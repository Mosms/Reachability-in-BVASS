import GenerateShort
import AckermannBVASS.TreeContexts

namespace AckermannBVASS.Inventory
open Rows Rank

variable {T : Table D d q} {k : Nat}

theorem edge_of_sides (bin : Binary (system T)) {τ : Transition (Fin q) d}
    {F : Vec d → Prop} {L R : List (Tree d (Fin q))} (mem : (τ,F) ∈ (system T).rules)
    (hx : F x)
    (eq : τ.children = L.map (fun t => t.root.1) ++ p :: R.map (fun t => t.root.1))
    (ok : ∀ t ∈ L ++ R, t.Valid (system T) ∧ t.height ≤ k) :
    short T k p τ.target (spineEffect τ x (L++R)) := by
  obtain ⟨cs,b,u⟩ := τ
  change cs = _ at eq
  subst cs
  have len := bin _ mem
  simp only [List.length_append,List.length_map,List.length_cons] at len
  cases L with
  | nil =>
    cases R with
    | nil =>
      refine .inl ⟨b,F,x,mem,hx,?_⟩
      funext j; simp [spineEffect,sumList,addEffect,intVec]
    | cons t ts =>
      have nil : ts = [] := List.length_eq_zero_iff.mp (by simp only [List.length_nil,List.length_cons] at len; omega)
      subst ts
      refine .inr ⟨t.root.1,_,t.root.2,.inl ⟨b,F,x,mem,hx,rfl⟩,
        ⟨t,rfl,(ok t (by simp)).1,(ok t (by simp)).2⟩,?_⟩
      funext j; simp [spineEffect,sumList,addEffect,intVec]
  | cons t ts =>
    have nil : ts = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    have nil' : R = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    subst ts R
    refine .inr ⟨t.root.1,_,t.root.2,.inr ⟨b,F,x,mem,hx,rfl⟩,
      ⟨t,rfl,(ok t (by simp)).1,(ok t (by simp)).2⟩,?_⟩
    funext j; simp [spineEffect,sumList,addEffect,intVec]

theorem below (bin : Binary (system T)) {t u : Tree d (Fin q)}
    (sub : t.Subtree u) (valid : u.Valid (system T)) (bound : u.height ≤ k+1) :
    t.Valid (system T) ∧ t.height ≤ k+1 ∧
    ∃ w, EffectWalk (short T k) t.root.1 u.root.1 w ∧
      wordEffect w = difference u.root.2 t.root.2 := by
  induction sub with
  | self => exact ⟨valid,bound,[],.nil,by funext j; simp [difference,wordEffect]⟩
  | @descend v ts τ z x mem _ ih =>
    obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp mem
    rw [Tree.Valid] at valid
    obtain ⟨⟨F,rule,label⟩,states,eq,children⟩ := valid
    have le := Tree.height_node_le.mp bound
    obtain ⟨ht,lt,w,path,word⟩ := ih (children v mem) (Nat.le_succ_of_le (le v mem))
    have step := edge_of_sides (p := v.root.1) (L := L) (R := R) (k := k) bin rule label
      (by simpa using states.symm) (by
        intro a ha
        have m : a ∈ L ++ v :: R := by
          rcases List.mem_append.mp ha with left | right
          · exact List.mem_append_left _ left
          exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
        exact ⟨children a m,le a m⟩)
    refine ⟨ht,lt,_,path.append (.cons step .nil),?_⟩
    rw [wordEffect_append,word]
    funext j
    have a := eq j
    simp [Tree.root,wordEffect,difference,addEffect,spineEffect,
      sumList_append,sumList_cons,add] at a ⊢
    omega

end AckermannBVASS.Inventory
