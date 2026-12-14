import ProjectRank
import LoopGrowth
import LinearTail
import PathCover
namespace AckermannBVASS.Siblings
open Rows Rank Inventory

def tagBound (solve : Unary.Solver D d) (U : Unary.Input D d q) (R : Nat) :=
  ∀ t ∈ Unary.tags solve U, ∀ i,
    (t.row.edge.update i + (t.colour.base i : Int)).natAbs ≤ R

def tableBound (solve : Unary.Solver D d) (T : Table D d q) (R : Nat) :=
  tagBound solve (singles T) R ∧ ∀ p, tagBound solve (twins T p) R

variable {solve : Unary.Solver D d} {sel : Fin n → Fin d} {T : Table D d q}
  {M : List (Mark q n)} {b : Vec n} {C : List (Mark q d)}

theorem genuine_bound {U : Unary.Input D d q} {y : Vec n} {p r : Fin q} {a : Effect n}
    (h : (⟨r,p,a⟩ : Edge (Fin q) n) ∈ reverse solve sel U y) (l : tagBound solve U R) :
    ∃ v, effects U p r v ∧ (∀ i, (v i).natAbs ≤ R) ∧
      ∀ j, a j = -(v (sel j) + (y j : Int)) := by
  obtain ⟨t,ht,h⟩ := List.mem_map.mp h
  have g := l t ht
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp ht
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj h
  exact ⟨_,⟨u,hu,rfl,rfl,c.base,c.base_mem,rfl⟩,g,fun _ => rfl⟩

theorem rule_inclusion (C : List (Mark q d)) (h : rule (system T) L p a) :
    rule (system (withLeaves T C)) L p a := by
  obtain ⟨e,X,v,m,ok,eq⟩ := h
  obtain ⟨t,u,f⟩ := List.mem_map.mp m
  exact ⟨e,X,v,List.mem_map.mpr ⟨t,List.mem_append_left _ u,f⟩,ok,eq⟩

theorem reverse_short (tags : tableBound solve T R)
    (h : BoundedLifts sel (withLeaves T C) M s)
    {p r : Fin q} {a : Effect n} (e : (graph solve sel T M).edge r p a) :
    ∃ v, short (withLeaves T C) s p r v ∧ edgeMagnitude v ≤ d*(R+s) ∧
      ∀ j, a j = -v (sel j) := by
  rcases List.mem_append.mp e with m | m
  · obtain ⟨v,t,u,g⟩ := genuine_bound m tags.1
    exact ⟨v,.inl (rule_inclusion _ ((singles_spec ..).mp t)),edge_upper _
      (fun i => Nat.le_trans (u i) (Nat.le_add_right ..)),fun j => by simpa [zero] using g j⟩
  obtain ⟨⟨i,y⟩,mem,f⟩ := List.mem_flatMap.mp m
  obtain ⟨v,t,u,g⟩ := genuine_bound f (tags.2 i)
  obtain ⟨w,hw,l,eq⟩ := h _ mem
  change project sel w = y at eq
  subst y
  have slot := (twins_spec ..).mp t
  refine ⟨_,.inr ⟨i,v,w,slot.imp (rule_inclusion _) (rule_inclusion _),hw,rfl⟩,
    edge_upper _ ?_,g⟩
  intro j
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (u j)
    (by simpa [intVec] using Nat.le_trans (norm_covers w j) l))

theorem reverse_trace (tags : tableBound solve T R)
    (h : BoundedLifts sel (withLeaves T C) M s)
    {p r : Fin q} {u : List (Effect n)}
    (path : EffectWalk (graph solve sel T M).edge r p u)
    (tr : Trace (intVec x) u (intVec y)) :
    ∃ v, EffectWalk (short (withLeaves T C) s) p r v ∧ v.length = u.length ∧
      wordMagnitude v ≤ u.length*(d*(R+s)) ∧
      Trace (intVec y) (v.map (Tail.mask sel)) (intVec x) := by
  induction path generalizing x with
  | nil =>
    have eq : x = y := by
      funext j
      have := congrFun tr.output j
      simp [intVec,wordEffect,addEffect] at this; omega
    subst y
    exact ⟨[],.nil,rfl,Nat.zero_le _,.nil (fun _ => Int.natCast_nonneg _)⟩
  | @cons r t a p u e _ ih =>
    cases tr with
    | cons _ tr =>
      let z : Vec n := fun j => (addEffect (intVec x) a j).toNat
      have eq : intVec z = addEffect (intVec x) a :=
        funext fun j => Int.toNat_of_nonneg (tr.start_nonneg j)
      rw [← eq] at tr
      obtain ⟨v,walk,l,m,g⟩ := ih tr
      obtain ⟨w,edge,bnd,f⟩ := reverse_short tags h e
      refine ⟨v++[w],walk.append (.cons edge .nil),by simp [l],?_,?_⟩
      · rw [wordMagnitude_append,List.length_cons,Nat.succ_mul]
        exact Nat.add_le_add m (by simpa [wordMagnitude] using bnd)
      rw [List.map_append]
      apply g.append
      have E : addEffect (intVec z) (Tail.mask sel w) = intVec x := by
        funext j
        rw [eq]; simp [addEffect,Tail.mask,f]; omega
      exact .cons (fun _ => Int.natCast_nonneg _) (by rw [E]; exact .nil (fun _ => Int.natCast_nonneg _))

theorem success_short (tags : tableBound solve T R)
    (h : BoundedLifts sel (withLeaves T C) M s)
    (hit : success solve sel T M b p z = true) :
    let l := UnaryPrune.bound (graph solve sel T M) b
    ∃ r x u, dominates x b ∧ EffectWalk (short (withLeaves T C) s) r p u ∧
      u.length ≤ l ∧ wordMagnitude u ≤ l*(d*(R+s)) ∧
      Trace (intVec x) (u.map (Tail.mask sel)) (intVec z) := by
  obtain ⟨r,x,w,l,t,e,g⟩ := UnaryPrune.short _ _ ((success_spec ..).mp hit)
  obtain ⟨u,a,f,m,v⟩ := reverse_trace tags h t e
  exact ⟨r,x,u,g,a,Nat.le_trans (Nat.le_of_eq f) l,Nat.le_trans m (Nat.mul_le_mul_right _ l),v⟩

end AckermannBVASS.Siblings
