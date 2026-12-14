import Directions

namespace AckermannBVASS.Pump
open Siblings Rows Tail

variable (solve : Unary.Solver D d) (T : Table D d q)

def samples (k : Nat) : List (Mark q d) :=
  (List.finRange q).flatMap fun p =>
    (solve (Height.roots T k p)).colours.map fun c => (p,c.base)

theorem real (k : Nat) : Real id T (samples solve T k) := by
  intro z h
  obtain ⟨p,_,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
  obtain ⟨t,rt,vt,_⟩ := (Height.roots_spec ..).mp c.base_mem
  exact ⟨_,⟨t,rt,vt⟩,rfl⟩

theorem covers (run : Reach (system T) p x) :
    ∃ K, ∀ k ≥ K, ∃ y, (p,y) ∈ samples solve T k ∧ dominates x y := by
  obtain ⟨t,rt,vt⟩ := run
  refine ⟨t.height,?_⟩
  intro k le
  obtain ⟨c,mem,ok⟩ := (solve (Height.roots T k p)).covers x
    ((Height.roots_spec ..).mpr ⟨t,rt,vt,le⟩)
  exact ⟨_,List.mem_flatMap.mpr ⟨p,List.mem_finRange p,List.mem_map.mpr ⟨c,mem,rfl⟩⟩,
    c.dominates_base x ok⟩

def net (k : Nat) : OrdinaryVASS d :=
  ⟨q,(graph solve id T (samples solve T k)).edges.map fun e =>
    ⟨e.target,e.source,negEffect e.update⟩⟩

theorem valid (e : (net solve T k).edge p r a) : edge T p r a := by
  obtain ⟨⟨s,t,b⟩,mem,h⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj h
  rcases List.mem_append.mp mem with h | h
  · obtain ⟨v,hv,eq⟩ := genuine solve id h
    have same : negEffect b = v := by
      funext i
      simp [negEffect,eq,zero]
    rw [same]
    exact .inl ((singles_spec ..).mp hv)
  · obtain ⟨⟨u,y⟩,m,w⟩ := List.mem_flatMap.mp h
    obtain ⟨v,hv,eq⟩ := genuine solve id w
    obtain ⟨x,hx,he⟩ := real solve T k _ m
    change x = y at he
    subst x
    refine .inr ⟨u,v,y,(twins_spec ..).mp hv,.start (.inl hx),?_⟩
    funext j
    simp [negEffect,eq,addEffect,intVec]

theorem approximation {p r : Fin q} {a : Effect d} (e : edge T p r a) :
    ∃ K, ∀ k ≥ K, ∃ b, (net solve T k).edge p r b ∧ ∀ j, b j ≤ a j := by
  rcases e with single | ⟨s,v,y,t,side,rfl⟩
  · obtain ⟨b,m,le⟩ := dominated solve id (zero d) ((singles_spec ..).mpr single)
    refine ⟨0,fun k _ => ⟨negEffect b,List.mem_map.mpr
      ⟨⟨r,p,b⟩,List.mem_append_left _ m,rfl⟩,fun j => ?_⟩⟩
    have h := le j
    simp [zero] at h
    simp only [negEffect]; omega
  · obtain ⟨K,h⟩ := covers solve T (Rank.sound (fun _ _ h => h) side)
    refine ⟨K,?_⟩
    intro k hk
    obtain ⟨z,hz,dom⟩ := h k hk
    obtain ⟨b,m,le⟩ := dominated solve id z ((twins_spec ..).mpr t)
    refine ⟨negEffect b,List.mem_map.mpr ⟨⟨r,p,b⟩,List.mem_append_right _
      (List.mem_flatMap.mpr ⟨(s,z),hz,m⟩),rfl⟩,fun j => ?_⟩
    have h := le j
    have := dom j
    simp only [id_eq,negEffect,addEffect,intVec] at h ⊢
    omega

end AckermannBVASS.Pump
