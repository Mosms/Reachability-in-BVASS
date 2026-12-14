import ChargeRule

namespace AckermannBVASS.Active
open Rows Rank Trees Relations Residue

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)

def test (p : Fin q) := (twins T p).any fun t => (Height.witness solve t.label).isSome

theorem test_spec (p : Fin q) : test solve T p = true ↔ side T p := by
  simp only [test,List.any_eq_true,Height.witness_spec,side,← twins_spec]
  constructor
  · rintro ⟨t,mem,x,h⟩
    exact ⟨_,_,_,t,mem,rfl,rfl,x,h,rfl⟩
  · rintro ⟨_,_,_,t,mem,_,_,x,h,_⟩
    exact ⟨t,mem,x,h⟩

def table : Table D d q :=
  T.filter (fun t => !t.1.children.isEmpty) ++
    ((List.finRange q).filter (test solve T)).map (Component.leaf (Strata.levels T solve le 0))

local notation "U" => table solve le T

theorem binary (bin : Binary (system T)) : Binary (system U) := by
  intro r hr
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  rcases List.mem_append.mp ht with h | h
  · exact bin _ (List.mem_map.mpr ⟨t,(List.mem_filter.mp h).1,rfl⟩)
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp h
  simp [Component.leaf]

theorem labels_iff (t : Component.Rule D d q) (p : Fin q) (ps : List (Fin q)) :
    t ∈ labels U ps p ↔
    (t ∈ labels T ps p ∧ ps ≠ []) ∨
      (ps = [] ∧ side T p ∧ Component.leaf (Strata.levels T solve le 0) p = t) := by
  simp only [labels,table,List.mem_filter,List.mem_append,List.mem_map,List.mem_finRange,true_and,
    Bool.not_eq_true',List.isEmpty_eq_false_iff,test_spec,Bool.and_eq_true,beq_iff_eq]
  constructor
  · rintro ⟨(⟨h,ne⟩ | ⟨s,h,rfl⟩),rfl,rfl⟩
    · exact .inl ⟨⟨h,rfl,rfl⟩,ne⟩
    · exact .inr ⟨rfl,h,rfl⟩
  · rintro (⟨⟨h,rfl,rfl⟩,ne⟩ | ⟨rfl,h,rfl⟩)
    · exact ⟨.inl ⟨h,ne⟩,rfl,rfl⟩
    · exact ⟨.inr ⟨_,h,rfl⟩,rfl,rfl⟩

theorem nonleaf {ps : List (Fin q)} (ne : ps ≠ []) (p : Fin q) (a : Effect d) :
    rule (system U) ps p a ↔ rule (system T) ps p a := by
  simp [used,labels_iff,ne]

theorem leaf (p : Fin q) (x : Vec d) :
    (Siblings.roots U).base p x ↔ side T p ∧ AtMost (Siblings.roots T) 0 p x := by
  conv => lhs; simp only [Siblings.roots,grammar,false_or,used,labels_iff,ne_eq,not_true_eq_false,and_false,true_and]
  constructor
  · rintro ⟨a,⟨t,⟨h,rfl⟩,v,hv,rfl⟩,eq⟩
    have e : x = v := by
      funext j
      apply Int.ofNat_inj.mp
      simpa [Component.leaf,addEffect,intVec] using eq j
    subst x
    exact ⟨h,(Strata.levels_spec T solve le 0 p v).mp hv⟩
  · rintro ⟨hs,h⟩
    exact ⟨_,⟨_,⟨hs,rfl⟩,x,(Strata.levels_spec T solve le 0 p x).mpr h,rfl⟩,
      fun j => by simp [Component.leaf,addEffect,intVec]⟩

theorem active : ActiveLeaves U := by
  intro p x hx
  obtain ⟨⟨s,r,a,e⟩,_⟩ := (leaf solve le T p x).mp hx
  refine ⟨p,x,⟨s,r,a,?_⟩,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
  rw [nonleaf solve le T (by simp),nonleaf solve le T (ps := [p,s]) (by simp)]
  exact e

end AckermannBVASS.Active
