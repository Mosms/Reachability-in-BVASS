import Rows
namespace AckermannBVASS.Rows
open Rank Relations Trees Spine Invariant

def point (D : Nat) (v : Vec d) : Form D d :=
  ⟨[⟨d,id,zeros (fun j : Fin d => (coord j).add (AffineTerm.const _ (-(v j : Int)))),[]⟩],
    by simp [PathFormula.BoundedDimension]⟩

theorem point_spec (D : Nat) (v x : Vec d) : (point D v).atVec x ↔ x = v := by
  simp only [point,Form.atVec,PathFormula.holds,List.mem_singleton,exists_eq_left,
    Disjunct.holds,zeros_iff,AffineTerm.value_add,coord_eval,AffineTerm.value_const,id_eq]
  constructor
  · rintro ⟨w,h,g,_⟩
    exact funext fun j => by have := h j; have := g j; omega
  · rintro rfl
    exact ⟨x,fun _ => rfl,fun j => by omega,by simp⟩

def joinSide (H : Form D d) (t : Unary.Row D d q) : Unary.Row D d q :=
  ⟨t.edge,t.label.post (H.action (fun _ => 0))⟩

def extendRows (T : Table D d q) (s : Fin m → Fin q) (H : Fin m → Form D d) :=
  singles T ++ (List.finRange m).flatMap fun i => (twins T (s i)).map (joinSide (H i))

variable (T : Table D d q) (Z : Fin q → Vec d → Prop)
local notation "G" => grammar (system T) Z

theorem extended (s : Fin m → Fin q) (H : Fin m → Form D d) (p r : Fin q) (x z : Vec d) :
    step (Unary.graph (extendRows T s H)) p r x z ↔
      (∃ a, (G).unary p r a ∧ ∀ j, (z j : Int) = (x j : Int) + a j) ∨
      ∃ i a v, ((G).pair p (s i) r a ∨ (G).pair (s i) p r a) ∧ (H i).atVec v ∧ pay x v a z := by
  rw [step_spec]
  simp only [grammar,← singles_spec,← twins_spec,Move,effects,extendRows,List.mem_append,
    List.mem_flatMap,List.mem_finRange,true_and,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,mem,h,g,w,ok,rfl⟩,eq⟩
    rcases mem with mem | ⟨i,u,mem,rfl⟩
    · exact .inl ⟨_,⟨t,mem,h,g,w,ok,rfl⟩,eq⟩
    · simp only [joinSide,Form.post_spec,Form.action_spec] at ok
      obtain ⟨b,hb,v,hv,sum⟩ := ok
      refine .inr ⟨i,_,v,⟨u,mem,h,g,b,hb,rfl⟩,hv,fun j => ?_⟩
      have h1 := sum j
      have h2 := eq j
      simp only [joinSide,addEffect,intVec,Int.add_zero] at h1 h2 ⊢
      omega
  · rintro (⟨_,⟨t,mem,h,g,w,ok,rfl⟩,eq⟩ | ⟨i,_,v,⟨t,mem,h,g,b,hb,rfl⟩,hv,eq⟩)
    · exact ⟨_,⟨t,.inl mem,h,g,w,ok,rfl⟩,eq⟩
    · refine ⟨_,⟨_,.inr ⟨i,t,mem,rfl⟩,h,g,add b v,?_,rfl⟩,fun j => ?_⟩
      · simp only [joinSide,Form.post_spec,Form.action_spec]
        exact ⟨b,hb,v,hv,fun j => by simp [add]⟩
      · have := eq j
        simp [add,joinSide,addEffect,intVec] at this ⊢
        omega

def seed (T : Table D d q) (A : Sets D d q) (r : Fin q) :=
  Form.union [A r,Form.union (labels T [] r) fun t =>
    (point D (zero d)).post (t.2.action t.1.update)] id

theorem seed_spec (A : Sets D d q) (ha : ∀ r x, (A r).atVec x ↔ Z r x) (r : Fin q) (x : Vec d) :
    (seed T A r).atVec x ↔ (G).base r x := by
  simp only [seed,Form.union_spec,List.mem_cons,List.not_mem_nil,or_false,id_eq,
    or_and_right,exists_or,exists_eq_left,ha,Form.post_spec,Form.action_spec,point_spec,grammar,used]
  apply or_congr_right
  constructor
  · rintro ⟨t,h,v,ok,eq⟩
    refine ⟨_,⟨t,h,v,ok,rfl⟩,fun j => ?_⟩
    have := eq j
    simp [zero,intVec,addEffect] at this ⊢
    omega
  · rintro ⟨_,⟨t,h,v,ok,rfl⟩,eq⟩
    refine ⟨t,h,v,ok,fun j => ?_⟩
    have := eq j
    simp [zero,intVec,addEffect] at this ⊢
    omega

end AckermannBVASS.Rows
