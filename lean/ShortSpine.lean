import Hull

namespace AckermannBVASS.Inventory
open Rows Rank Siblings Relations

def short (T : Table D d q) (k : Nat) (p r : Fin q) (a : Effect d) :=
  rule (system T) [p] r a ∨ ∃ s b y,
    (rule (system T) [p,s] r b ∨ rule (system T) [s,p] r b) ∧
    Height.small (system T) k s y ∧ a = addEffect b (intVec y)

theorem actual {T : Table D d q} (e : short T k p r a) : Tail.edge T p r a := by
  rcases e with h | ⟨s,b,y,u,⟨t,h,v,_⟩,rfl⟩
  · exact .inl h
  exact .inr ⟨s,b,y,u,.start (.inl ⟨t,h,v⟩),rfl⟩

variable (T : Table D d q) (k : Nat)

def lifted := extendRows T id (Height.roots T k)

theorem lifted_spec (p r : Fin q) (a : Effect d) :
    effects (lifted T k) p r a ↔ short T k p r a := by
  simp only [lifted,extendRows,effects,List.mem_append,List.mem_flatMap,List.mem_finRange,true_and,
    List.mem_map]
  constructor
  · rintro ⟨t,mem,h,g,x,hx,rfl⟩
    rcases mem with mem | ⟨i,u,mem,rfl⟩
    · exact .inl ((singles_spec ..).mp ⟨_,mem,h,g,x,hx,rfl⟩)
    · obtain ⟨v,hv,y,hy,eq⟩ := (show ∃ v, u.label.atVec v ∧ ∃ y,
        (Height.roots T k i).atVec y ∧ Spine.pay v y (fun _ => 0) x from by
          simpa only [joinSide,Form.post_spec,Form.action_spec] using hx)
      refine .inr ⟨i,_,y,(twins_spec ..).mp ⟨u,mem,h,g,v,hv,rfl⟩,
        (Height.roots_spec T k i y).mp hy,?_⟩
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
      exact ⟨x,hx,y,(Height.roots_spec T k i y).mpr t,fun j => by simp [add]⟩
    · funext j; simp [addEffect,intVec,add,joinSide,Int.add_assoc]

def height := Height.bound T (zero d)

structure Tag (D d q : Nat) where
  row : Unary.Row D d q
  colour : TailColour row.label.atVec

variable (paths : Family.Paths D)

def tags := (lifted T (height T)).flatMap fun r =>
  (Family.formula paths r.label).colours.map (Tag.mk r)

theorem row_mem (h : t ∈ tags T paths) : t.row ∈ lifted T (height T) := by
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact hr

def Tag.move (t : Tag D d q) (v : Vec d) : Edge (Fin q) d :=
  ⟨t.row.edge.source,t.row.edge.target,addEffect t.row.edge.update (intVec v)⟩

theorem choice (h : t ∈ tags T paths) (ok : t.row.label.atVec v) :
    Tail.edge T t.row.edge.source t.row.edge.target (t.move v).update :=
  actual ((lifted_spec T (height T) ..).mp ⟨t.row,row_mem T paths h,rfl,rfl,v,ok,rfl⟩)

def baseGraph : OrdinaryVASS d :=
  ⟨q,(tags T paths).map fun t => t.move t.colour.base⟩

theorem base_edge {p r : Fin q} (e : (baseGraph T paths).edge p r a) : Tail.edge T p r a := by
  obtain ⟨t,mem,h⟩ := List.mem_map.mp e
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj h
  exact choice T paths mem t.colour.base_mem

theorem base_walk {p r : Fin q} (path : EffectWalk (baseGraph T paths).edge p r w) :
    EffectWalk (Tail.edge T) p r w := by
  induction path with
  | nil => exact .nil
  | cons e _ ih => exact .cons (base_edge T paths e) ih

end AckermannBVASS.Inventory
