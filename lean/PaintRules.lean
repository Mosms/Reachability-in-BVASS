import Paint

namespace AckermannBVASS.Paint
open Rank

variable (f : Fin n → Fin q) (S : System (Fin q) d)

def lift : System (Fin n) d :=
  ⟨(Store.choices n).flatMap fun cs => (List.finRange n).flatMap fun r =>
    ((S.rules.filter fun t => t.1.children == cs.map f && t.1.target == f r).map
      fun t => (Transition.mk cs t.1.update r,t.2))⟩

theorem mem (τ : Transition (Fin n) d) (X) :
    (τ,X) ∈ (lift f S).rules ↔ τ.children.length ≤ 2 ∧ (rename f τ,X) ∈ S.rules := by
  simp only [lift,List.mem_flatMap,List.mem_map,List.mem_filter,Store.choices_spec,List.mem_finRange,
    true_and,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨cs,len,r,⟨⟨l,a,p⟩,Y⟩,⟨m,h,g⟩,eq⟩
    dsimp at h g eq
    subst l p
    cases eq
    exact ⟨len,m⟩
  · rintro ⟨len,h⟩
    cases τ
    exact ⟨_,len,_,_,⟨h,rfl,rfl⟩,rfl⟩

theorem negative (neg : maxNegative (S := S) W) : maxNegative (S := lift f S) W := by
  rintro ⟨τ,X⟩ h j
  exact neg _ ((mem ..).mp h).2 j

theorem valid (t : Tree d (Fin n))  :
    t.Valid (lift f S) → (erase f t).Valid S := by
  induction t using induct with
  | step τ z x ts ih =>
    rw [erase,Tree.Valid,Tree.Valid]
    simp only [mem,List.map_map,Function.comp_def,root,List.forall_mem_map,rename]
    rintro ⟨⟨X,⟨_,m⟩,e⟩,cs,v,h⟩
    refine ⟨⟨X,m,e⟩,?_,v,fun u hu => ih u hu (h u hu)⟩
    rw [← cs,List.map_map]; rfl

def Painted (code : Fin q → Vec d → Fin n) (t : Tree d (Fin n)) :=
  ∀ u : Tree d (Fin n), u.Subtree t → u.root.1 = code (f u.root.1) u.root.2

theorem paint (code : Fin q → Vec d → Fin n) (back : ∀ p x, f (code p x) = p)
    (bin : Binary S) (t : Tree d (Fin q)) (good : t.Valid S) :
    ∃ u, erase f u = t ∧ u.Valid (lift f S) ∧ Painted f code u := by
  classical
  induction t using induct with
  | step τ z x ts ih =>
    rw [Tree.Valid] at good
    obtain ⟨⟨X,m,hz⟩,states,eq,kids⟩ := good
    let dec := fun a : {t // t ∈ ts} => Classical.choose (ih _ a.property (kids _ a.property))
    let us := ts.attach.map dec
    have ok (a : {t // t ∈ ts}) : erase f (dec a) = a.val ∧ (dec a).Valid (lift f S) ∧
        Painted f code (dec a) := Classical.choose_spec (ih _ a.property (kids _ a.property))
    have proj : us.map (erase f) = ts := by
      unfold us
      rw [List.map_map]
      apply (List.map_congr_left (fun a _ => (ok a).1)).trans
      simp
    have cs : (us.map (fun t => t.root.1)).map f = τ.children := by
      rw [← proj] at states
      simpa [Function.comp_def] using states
    let rule := Transition.mk (us.map (fun t => t.root.1)) τ.update (code τ.target x)
    have r : rename f rule = τ := by simp [rule,rename,cs,back]
    refine ⟨.node rule z x us,by rw [erase,r,proj],Tree.valid_node
      ⟨X,(mem ..).mpr ⟨?_,by rw [r]; exact m⟩,hz⟩ rfl ?_ ?_,?_⟩
    · have len := bin _ m
      change τ.children.length ≤ 2 at len
      rw [← cs,List.length_map] at len
      exact len
    · rw [← proj] at eq
      simpa [Function.comp_def] using eq
    · intro u hu
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hu
      exact (ok a).2.1
    · intro u sub
      cases sub with
      | self => simp [Tree.root,rule,back]
      | descend h down =>
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
        exact (ok a).2.2 _ down

end AckermannBVASS.Paint
