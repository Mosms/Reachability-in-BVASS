import LabelSum

namespace AckermannBVASS.LabelWord
open Batch Rank Marks

inductive Spells (T : Word D d q) :
    List (Fin q) → List (Segment d) → List (Effect d) → Prop
  | nil : Spells T [] [] []
  | cons {t : Letter D d q} (m : t ∈ T) (ok : (label t).atVec z)
      (rest : Spells T ss u w) :
      Spells T (t.1.target :: ss) (raw t.1.update z v :: u)
        (addEffect t.1.update (intVec z) :: w)

variable {T : Word D d q}

theorem append (a : Spells T ss u w) (b : Spells T rs v l) :
    Spells T (ss++rs) (u++v) (w++l) := by
  induction a with
  | nil => exact b
  | cons m ok _ ih => exact .cons m ok ih

def blocks : (L : Word D d q) → Vec (width L) → List (List (Effect d)) → List (Segment d)
  | [],_,_ => []
  | t::L,z,v::vs => raw t.1.update (project (Fin.castAdd (width L)) z) v ::
      blocks L (project (Fin.natAdd d) z) vs
  | _::_,_,[] => []

theorem encode (h : Spells T ss u w) :
    ∃ L : Word D d q, ∃ z : Vec (width L), ∃ vs,
      L ⊆ T ∧ (labels L).atVec z ∧ ss = L.map (fun t => t.1.target) ∧
        vs.length = L.length ∧ u = blocks L z vs ∧ w = updates L z := by
  induction h with
  | nil => exact ⟨[],zero 0,[],by simp,Relations.Form.trivial_ok ..,rfl,rfl,rfl,rfl⟩
  | @cons z ss u w v t m ok _ ih =>
    obtain ⟨L,y,vs,sub,valid,rfl,len,rfl,rfl⟩ := ih
    refine ⟨t::L,Relations.pack z y,v::vs,List.cons_subset.mpr ⟨m,sub⟩,
      (cons ..).mpr ⟨ok,valid⟩,rfl,by simp [len],?_,(update_cons ..).symm⟩
    change _ = raw _ (project _ (Relations.pack z y)) v ::
      blocks L (project _ (Relations.pack z y)) vs
    rw [show project (Fin.castAdd (width L)) (Relations.pack z y) = z from
        funext fun _ => Relations.pack_l ..,
      show project (Fin.natAdd d) (Relations.pack z y) = y from funext fun _ => Relations.pack_r ..]

theorem letter {τ : Transition (Fin (q+q)) d} (v : (Tree.node τ z x ts).Valid (Expand.plain T)) :
    ∃ t ∈ T, t.1.target = state τ.target ∧ t.1.update = τ.update ∧ (label t).atVec z := by
  rw [Tree.Valid] at v
  obtain ⟨⟨X,m,hz⟩,states,eq,_⟩ := v
  obtain ⟨c,_,h⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,_,e⟩ := List.mem_map.mp h
    cases e; contradiction
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with e | e <;> cases e <;>
    refine ⟨t,ht,by simp [liftRule],rfl,(label_spec ..).mpr ⟨hz,?_⟩⟩ <;>
    intro emp j <;>
    simp [liftRule,emp,Marks.children] at states <;>
    subst ts <;>
    have := eq j <;>
    simp [liftRule,sumList] at this <;>
    simp only [addEffect,intVec] <;> omega

end AckermannBVASS.LabelWord
