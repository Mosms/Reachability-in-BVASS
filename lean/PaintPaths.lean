import PaintBox

namespace AckermannBVASS.Expand
open Rows Rank Marks

abbrev plain (T : Table D d q) := annotated (system T) (fun _ _ => False)

variable {T : Table D d q} {t : Run q d}

theorem binary (bin : Binary (system T)) : Binary (plain T) := by
  rintro ⟨τ,X⟩ m
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp m
  have len (ps : List (Fin q)) : (children c ps).length = ps.length := by
    cases ps <;> simp [children]
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,_,e⟩ := List.mem_map.mp h
    cases e; simp [liftRule,children]
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e | e <;> cases e <;> simpa [liftRule,len] using bin u hu

theorem forget {ps : List (Fin (q+q))} {p : Fin (q+q)}
    (h : rule (plain T) ps p a) :
    rule (system T) (ps.map state) (state p) a ∨
      rule (system T) (ps.map state).reverse (state p) a := by
  obtain ⟨b,X,v,m,hv,rfl⟩ := h
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp m
  have back (l : List (Fin q)) : (children c l).map state = l := by
    cases l <;> simp [children,Function.comp_def]
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,_,e⟩ := List.mem_map.mp h
    cases e; contradiction
  obtain ⟨⟨⟨l,u,r⟩,Y⟩,hu,mem⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons,List.not_mem_nil,or_false,liftRule] at mem
  rcases mem with e | e
  · cases e
    simp only [back,state_tag]
    exact .inl ⟨_,_,_,hu,hv,rfl⟩
  · cases e
    simp only [back,state_tag,List.reverse_reverse]
    exact .inr ⟨_,_,_,hu,hv,rfl⟩

theorem reachable (bin : Binary (system T)) (valid : t.Valid (plain T)) :
    Reach (system T) (state t.root.1) t.root.2 := by
  obtain ⟨k,h⟩ := bounded_rank (binary bin) (fun _ _ => False) ⟨t,rfl,valid⟩
  suffices AtMost (Siblings.roots T) k (state t.root.1) t.root.2 from
    Rank.sound (fun _ _ f => f.elim) this
  change AtMost _ k t.root.1 t.root.2 at h
  generalize t.root.1 = p, t.root.2 = x at *
  induction h with
  | start e =>
    rcases e with no | ⟨a,m,eq⟩
    · contradiction
    exact .start (.inr ⟨a,(forget m).elim id id,eq⟩)
  | up _ ih => exact .up ih
  | one e _ eq ih => exact .one ((forget e).elim id id) ih eq
  | two e _ _ eq l r =>
    refine .two ?_ l r eq
    rcases e with e | e
    · exact forget e
    · exact (forget e).symm

theorem edge (bin : Binary (system T)) (h : SpineEdge (plain T) p r a) :
    Tail.edge T (state p) (state r) a := by
  obtain ⟨⟨cs,b,u⟩,F,x,L,R,mem,hx,rfl,eq,ok,rfl⟩ := h
  change cs = _ at eq
  subst cs
  have len := binary bin _ mem
  simp only [List.length_append,List.length_map,List.length_cons] at len
  have orig := forget (T := T) (a := addEffect b (intVec x)) ⟨b,F,x,mem,hx,rfl⟩
  cases L with
  | nil =>
    cases R with
    | nil =>
      left
      rw [show spineEffect _ x ([] ++ [] : List (Run _ _)) = addEffect b (intVec x)
        from (by funext j; simp [spineEffect,addEffect,intVec,sumList])]
      exact orig.elim id id
    | cons t ts =>
      have nil : ts = [] := List.length_eq_zero_iff.mp (by simp only [List.length_nil,List.length_cons] at len; omega)
      subst ts
      exact .inr ⟨_,_,_,orig,.start (.inl (reachable bin (ok t (by simp)))),
        by funext j; simp [spineEffect,addEffect,intVec,sumList]⟩
  | cons t ts =>
    have nil : ts = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    have nil' : R = [] := List.length_eq_zero_iff.mp (by simp at len; omega)
    subst ts R
    exact .inr ⟨_,_,_,orig.symm,.start (.inl (reachable bin (ok t (by simp)))),
      by funext j; simp [spineEffect,addEffect,intVec,sumList]⟩

theorem path (bin : Binary (system T)) (h : EffectWalk (SpineEdge (plain T)) p r w) :
    EffectWalk (Tail.edge T) (state p) (state r) w := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (edge bin e) ih

end AckermannBVASS.Expand
