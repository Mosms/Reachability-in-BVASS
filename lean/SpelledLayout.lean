import Spelling

namespace AckermannBVASS.LabelWord
open Batch Rank Marks
variable {T : Word D d q}

theorem length_bound (bin : Binary (Rows.system T)) {t : Run q d}
    (v : t.Valid (Expand.plain T)) (le : t.height ≤ k) : (order t).length < 2^k := by
  induction k generalizing t with
  | zero => have := t.height_pos; omega
  | succ k ih =>
    cases t with
    | node τ z x ts =>
      have all (u) (h : u ∈ ts) := ih (Tree.valid_child v h) (Tree.height_node_le.mp le u h)
      rw [Tree.Valid] at v
      obtain ⟨⟨X,m,_⟩,states,_⟩ := v
      have len : ts.length ≤ 2 := by simpa using
        (states ▸ Expand.binary bin _ m : (ts.map (fun t => t.root.1)).length ≤ 2)
      rw [order,Nat.pow_succ]
      have pos : 0 < 2^k := Nat.pow_pos (by decide)
      cases ts with
      | nil => simp; omega
      | cons u ts =>
        have l := all u List.mem_cons_self
        cases ts with
        | nil => simp; omega
        | cons w ws =>
          have r := all w (by simp)
          cases ws with
          | nil => simp; omega
          | cons => simp at len

theorem spelling {t : Run q d} {E : Fin (q+q) → Fin (q+q) → Effect d → Prop}
    (shape : Layout E t u) (valid : t.Valid (Expand.plain T)) :
    ∃ w, Spells T (order t) u w ∧ wordEffect w = intVec t.root.2 := by
  refine Layout.rec (motive_1 := fun t u _ => t.Valid (Expand.plain T) →
    ∃ w, Spells T (order t) u w ∧ wordEffect w = intVec t.root.2)
    (motive_2 := fun ts us _ => (∀ t ∈ ts, t.Valid (Expand.plain T)) →
      ∃ w, Spells T (ts.flatMap order) us.flatten w ∧
        wordEffect w = intVec (sumList (ts.map fun t => t.root.2))) ?_ ?_ ?_ shape valid
  · intro ts us τ v z x _ _ ih ok
    obtain ⟨t,mem,rt,eq,hz⟩ := letter ok
    rw [Tree.Valid] at ok
    obtain ⟨w,hw,e⟩ := ih ok.2.2.2
    rw [order,← rt,← eq]
    refine ⟨_,append hw (.cons mem hz .nil),?_⟩
    rw [wordEffect_append,e,wordEffect_cons,eq]
    funext j
    have := ok.2.2.1 j
    simp [Tree.root] at this
    simp [Tree.root,addEffect,intVec,wordEffect]
    omega
  · intro _
    exact ⟨[],.nil,by funext j; simp [intVec,sumList,wordEffect]⟩
  · intro t u ts us _ _ one many all
    obtain ⟨w,hw,e⟩ := one (all _ List.mem_cons_self)
    obtain ⟨l,hl,f⟩ := many (fun _ h => all _ (List.mem_cons_of_mem _ h))
    refine ⟨_,append hw hl,?_⟩
    rw [wordEffect_append,e,f,List.map_cons,sumList_cons]
    funext j; simp [intVec,addEffect,add]

end AckermannBVASS.LabelWord
