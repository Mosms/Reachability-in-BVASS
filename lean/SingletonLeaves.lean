import LiftCache

namespace AckermannBVASS.Siblings
open Rows Trees Relations

def singletonRow (D : Nat) (u : Mark q d) : Transition (Fin q) d × Form D d :=
  (⟨[],fun _ => 0,u.1⟩,point D u.2)

def withLeaves (T : Table D d q) (L : List (Mark q d)) : Table D d q :=
  T ++ L.map (singletonRow D)

variable {T : Table D d q} {L : List (Mark q d)}

theorem cached_leaf (T : Table D d q) {u : Mark q d} (m : u ∈ L) :
    Height.small (system (withLeaves T L)) 1 u.1 u.2 := by
  have h : singletonRow D u ∈ withLeaves T L := List.mem_append_right _ (List.mem_map.mpr ⟨u,m,rfl⟩)
  exact ⟨.node (singletonRow D u).1 u.2 u.2 [],rfl,Tree.valid_node
    ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,(point_spec ..).mpr rfl⟩ rfl
    (fun j => by simp [singletonRow,sumList]) (by simp),Tree.height_node_le.mpr (by simp)⟩

theorem withLeaves_valid (L : List (Mark q d)) (t : Tree d (Fin q))
    (h : t.Valid (system T)) : t.Valid (system (withLeaves T L)) := by
  cases t with
  | node r v y ts =>
    rw [Tree.Valid] at h
    obtain ⟨⟨X,m,ok⟩,cs,eq,hv⟩ := h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp m
    exact Tree.valid_node ⟨X,List.mem_map.mpr ⟨a,List.mem_append_left _ ha,e⟩,ok⟩ cs eq
      (fun t ht => withLeaves_valid L t (hv t ht))
termination_by sizeOf t
decreasing_by
  have := List.sizeOf_lt_of_mem ht
  simp_all; omega

theorem withLeaves_spec (valid : ∀ u ∈ L, Reach (system T) u.1 u.2) :
    Reach (system (withLeaves T L)) p x ↔ Reach (system T) p x := by
  constructor
  · intro run
    apply reach_covered _ run
    intro r v y ts hv ih
    rw [Tree.Valid] at hv
    obtain ⟨⟨X,hX,ok⟩,cs,eq,_⟩ := hv
    obtain ⟨t,ht,e⟩ := List.mem_map.mp hX
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    rcases List.mem_append.mp ht with h | h
    · have aux : ∀ z ∈ ts.map Tree.root, Reach (system T) z.1 z.2 := by
        intro z hz
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
        exact ih u hu
      obtain ⟨us,roots,sound⟩ := Arity.collect _ aux
      have left := congrArg (List.map Prod.fst) roots
      have right := congrArg (List.map Prod.snd) roots
      simp only [List.map_map,Function.comp_def] at left right
      exact ⟨.node t.1 v y us,rfl,Tree.valid_node ⟨_,List.mem_map.mpr ⟨_,h,rfl⟩,ok⟩
        (left.trans cs) (by rw [right]; exact eq) sound⟩
    obtain ⟨u,m,rfl⟩ := List.mem_map.mp h
    simp [singletonRow] at cs
    subst ts
    have ev : v = u.2 := (point_spec ..).mp ok
    have same : y = v := by
      funext j
      have := eq j
      simp [singletonRow,sumList] at this
      omega
    rw [same,ev]
    exact valid _ m
  · rintro ⟨t,rt,h⟩
    exact ⟨t,rt,withLeaves_valid L t h⟩
end AckermannBVASS.Siblings
