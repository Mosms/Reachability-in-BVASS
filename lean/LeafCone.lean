import SingletonLeaves
namespace AckermannBVASS.Siblings
open Rows Rank Tail

variable {T : Table D d q} {C : List (Mark q d)} {sel : Fin n → Fin d}
    {H : Fin m → Effect d} {b : Vec n} {w : Vec d}

theorem leaf_rule (T : Table D d q) (C : List (Mark q d)) (i : Fin q) (L : List (Fin q)) :
    rule (system (withLeaves T C)) (i::L) p a ↔ rule (system T) (i::L) p a := by
  constructor
  · rintro ⟨u,X,v,m,ok,e⟩
    obtain ⟨t,h,r⟩ := List.mem_map.mp m
    rcases List.mem_append.mp h with g | g
    · exact ⟨u,X,v,List.mem_map.mpr ⟨t,g,r⟩,ok,e⟩
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp g
    simp [singletonRow] at r
  rintro ⟨u,X,v,m,ok,e⟩
  obtain ⟨t,h,r⟩ := List.mem_map.mp m
  exact ⟨u,X,v,List.mem_map.mpr ⟨t,List.mem_append_left _ h,r⟩,ok,e⟩

theorem leaf_edges (valid : ∀ u ∈ C, Reach (system T) u.1 u.2) :
    Tail.edge (withLeaves T C) = Tail.edge T := by
  funext p r a
  apply propext
  constructor
  · rintro (e | ⟨s,v,y,slot,t,rfl⟩)
    · exact .inl ((leaf_rule ..).mp e)
    exact .inr ⟨s,v,y,slot.imp (leaf_rule ..).mp (leaf_rule ..).mp,
      .start (.inl ((withLeaves_spec valid).mp (Rank.sound (fun _ _ h => h) t))),rfl⟩
  rintro (e | ⟨s,v,y,slot,t,rfl⟩)
  · exact .inl ((leaf_rule ..).mpr e)
  exact .inr ⟨s,v,y,slot.imp (leaf_rule ..).mpr (leaf_rule ..).mpr,
    .start (.inl ((withLeaves_spec valid).mpr (Rank.sound (fun _ _ h => h) t))),rfl⟩

theorem leaf_cone (valid : ∀ u ∈ C, Reach (system T) u.1 u.2) (g : Cone sel T b H w) :
    Cone sel (withLeaves T C) b H w := by
  have e := leaf_edges valid
  refine ⟨g.dir,g.lattice,by rw [e]; exact g.walks,by rw [e]; exact g.cycles,
    by rw [e]; exact g.conn,?_,?_⟩
  · unfold Negative; rw [e]; exact g.neg
  intro p v
  obtain ⟨x,h,u⟩ := g.cofinal p v
  exact ⟨x,(withLeaves_spec valid).mpr h,u⟩

theorem leaf_charges (valid : ∀ u ∈ C, Reach (system T) u.1 u.2)
    (ok : Cosets.charges T H a) : Cosets.charges (withLeaves T C) H a :=
  fun p x h => ok p x ((withLeaves_spec valid).mp h)

end AckermannBVASS.Siblings
