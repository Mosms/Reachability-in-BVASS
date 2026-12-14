import PositiveRank

namespace AckermannBVASS.Compact
open Rows Rank Relations Siblings

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    (s : Fin m → Fin q)

def lifted := extendRows T id (Strata.levels T solve le 0)

theorem lifted_spec (p r : Fin q) (a : Effect d) :
    effects (lifted solve le T) p r a ↔ Batch.edge (roots T) 0 p r a := by
  simp only [lifted,extendRows,effects,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_map]
  constructor
  · rintro ⟨t,mem,h,g,x,hx,rfl⟩
    rcases mem with mem | ⟨i,u,mem,rfl⟩
    · exact .inl ((singles_spec ..).mp ⟨_,mem,h,g,x,hx,rfl⟩)
    · obtain ⟨v,hv,y,hy,eq⟩ := (show ∃ v, u.label.atVec v ∧ ∃ y,
        (Strata.levels T solve le 0 i).atVec y ∧ Spine.pay v y (fun _ => 0) x from by
          simpa only [joinSide,Form.post_spec,Form.action_spec] using hx)
      refine .inr ⟨i,_,y,(twins_spec ..).mp ⟨u,mem,h,g,v,hv,rfl⟩,
        (Strata.levels_spec T solve le 0 i y).mp hy,?_⟩
      funext j
      have := eq j
      simp [joinSide,addEffect,intVec] at this ⊢
      omega
  · rintro (e | ⟨i,b,y,e,t,rfl⟩)
    · obtain ⟨u,mem,h,g,x,hx,rfl⟩ := (singles_spec ..).mpr e
      exact ⟨u,.inl mem,h,g,x,hx,rfl⟩
    obtain ⟨u,mem,h,g,x,hx,rfl⟩ := (twins_spec ..).mpr e
    refine ⟨_,.inr ⟨i,u,mem,rfl⟩,h,g,add x y,?_,?_⟩
    · simp only [joinSide,Form.post_spec,Form.action_spec]
      exact ⟨x,hx,y,(Strata.levels_spec T solve le 0 i y).mpr t,fun j => by simp [add]⟩
    · funext j; simp [addEffect,intVec,add,joinSide,Int.add_assoc]

def localRows (is : List (Fin m)) (r : Fin m) : List (Effect d × Form D d) :=
  match is with
  | [] => [(fun _ => 0,Strata.levels T solve le 1 (s r))]
  | [i] => ((lifted solve le T).filter fun t =>
      t.edge.source == s i && t.edge.target == s r).map fun t => (t.edge.update,t.label)
  | i::j::xs => (labels T ((i::j::xs).map s) (s r)).map fun t => (t.1.update,t.2)

def table : Table D d m :=
  (Store.choices m).flatMap fun is => (List.finRange m).flatMap fun r =>
    (localRows solve le T s is r).map fun t => (⟨is,t.1,r⟩,t.2)

local notation "U" => table solve le T s

theorem binary : Binary (system U) := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  obtain ⟨is,m,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact (Store.choices_spec _).mp m

theorem used (is : List (Fin m)) (r : Fin m) (a : Effect d) (len : is.length ≤ 2) :
    rule (system U) is r a ↔
    ∃ t ∈ localRows solve le T s is r, ∃ v, t.2.atVec v ∧ a = addEffect t.1 (intVec v) := by
  rw [Rows.used]
  simp only [labels,table,List.mem_filter,Bool.and_eq_true,beq_iff_eq,List.mem_flatMap,
    List.mem_finRange,true_and,Store.choices_spec,List.mem_map]
  constructor
  · rintro ⟨_,⟨⟨js,_,p,t,ht,rfl⟩,rfl,rfl⟩,v,hv,rfl⟩
    exact ⟨t,ht,v,hv,rfl⟩
  · rintro ⟨t,ht,v,hv,rfl⟩
    exact ⟨_,⟨⟨is,len,r,t,ht,rfl⟩,rfl,rfl⟩,v,hv,rfl⟩

theorem one (p r : Fin m) (a : Effect d) :
    rule (system U) [p] r a ↔ Batch.edge (roots T) 0 (s p) (s r) a := by
  rw [used _ _ _ _ _ _ _ (by simp),← lifted_spec solve le T]
  simp only [localRows,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq,effects]
  constructor
  · rintro ⟨_,⟨u,⟨m,h,g⟩,rfl⟩,v,hv,rfl⟩
    exact ⟨u,m,h,g,v,hv,rfl⟩
  · rintro ⟨u,m,h,g,v,hv,rfl⟩
    exact ⟨_,⟨u,⟨m,h,g⟩,rfl⟩,v,hv,rfl⟩

theorem two (i j r : Fin m) (a : Effect d) :
    rule (system U) [i,j] r a ↔ rule (system T) [s i,s j] (s r) a := by
  rw [used _ _ _ _ _ _ _ (by simp),Rows.used]
  simp only [localRows,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩,v,hv,rfl⟩
    exact ⟨t,ht,v,hv,rfl⟩
  · rintro ⟨t,ht,v,hv,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,v,hv,rfl⟩

theorem start (p : Fin m) (x : Vec d) :
    (roots U).base p x ↔ AtMost (roots T) 1 (s p) x := by
  change (False ∨ ∃ a, rule (system U) [] p a ∧ ∀ j, (x j : Int) = a j) ↔ _
  simp only [false_or,used solve le T s [] p _ (by simp),localRows,List.mem_singleton,exists_eq_left]
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,eq⟩
    have e : x = v := by funext j; apply Int.ofNat_inj.mp; simpa [addEffect,intVec] using eq j
    subst x
    exact (Strata.levels_spec T solve le 1 _ _).mp hv
  · intro h
    exact ⟨_,⟨x,(Strata.levels_spec T solve le 1 _ _).mpr h,rfl⟩,fun j => by simp [addEffect,intVec]⟩

end AckermannBVASS.Compact
