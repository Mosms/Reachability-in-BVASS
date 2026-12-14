import EarlyCover
import Catalogue
import AckermannBVASS.OrdinaryCover

namespace AckermannBVASS.Siblings
open Rank Rows

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d)

def reverse (U : Unary.Input D d q) (y : Vec n) : List (Edge (Fin q) n) :=
  (Unary.tags solve U).map fun t =>
    ⟨t.row.edge.target,t.row.edge.source,
      fun j => -(t.row.edge.update (sel j) + t.colour.base (sel j) + (y j : Int))⟩

theorem dominated {U : Unary.Input D d q} (y : Vec n) (h : effects U p r a) :
    ∃ b, (⟨r,p,b⟩ : Edge (Fin q) n) ∈ reverse solve sel U y ∧
      ∀ j, -(a (sel j) + (y j : Int)) ≤ b j := by
  obtain ⟨t,ht,rfl,rfl,x,hx,rfl⟩ := h
  obtain ⟨c,hc,mem⟩ := (solve t.label).covers x hx
  refine ⟨_,List.mem_map.mpr ⟨⟨t,c⟩,List.mem_flatMap.mpr
    ⟨t,ht,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,rfl⟩,fun j => ?_⟩
  have := c.dominates_base x mem (sel j)
  simp only [addEffect,intVec]
  omega

theorem genuine {U : Unary.Input D d q} {y : Vec n} {p r : Fin q} {b : Effect n}
    (h : (⟨r,p,b⟩ : Edge (Fin q) n) ∈ reverse solve sel U y) :
    ∃ a, effects U p r a ∧ ∀ j, b j = -(a (sel j) + (y j : Int)) := by
  obtain ⟨t,ht,h⟩ := List.mem_map.mp h
  obtain ⟨u,hu,m⟩ := List.mem_flatMap.mp ht
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj h
  exact ⟨_,⟨u,hu,rfl,rfl,c.base,c.base_mem,rfl⟩,fun _ => rfl⟩

variable (T : Table D d q) (M : List (Mark q n)) (b : Vec n)

def graph : OrdinaryVASS n :=
  ⟨q,reverse solve sel (singles T) (zero n) ++
    M.flatMap (fun a => reverse solve sel (twins T a.1) a.2)⟩

def success (p : Fin q) (x : Vec n) :=
  basisCoversB (UnaryPrune.early (graph solve sel T M) b) (p,x)

theorem success_spec (p : Fin q) (x : Vec n) :
    success solve sel T M b p x = true ↔ CoverAt (graph solve sel T M).graph b p x := by
  rw [success,basisCoversB_correct]
  exact UnaryPrune.early_spec (graph solve sel T M) b p x

def Fails (p : Fin q) (x : Vec d) := success solve sel T M b p (project sel x) = false

variable {solve sel T M b}

theorem parent {x z : Vec d} {p r : Fin q} {a : Effect n}
    (fail : Fails solve sel T M b r z)
    (edge : (⟨r,p,a⟩ : Edge (Fin q) n) ∈ (graph solve sel T M).edges)
    (ge : ∀ j, (x (sel j) : Int) ≤ (z (sel j) : Int) + a j) :
    Fails solve sel T M b p x := by
  apply Bool.eq_false_iff.mpr
  intro hit
  let y : Vec n := fun j => ((z (sel j) : Int) + a j).toNat
  have step : AckermannBVASS.step (graph solve sel T M).graph r p (project sel z) y := by
    refine OrdinaryVASS.step_iff.mpr ⟨a,edge,fun j => ?_⟩
    have := ge j
    simp [y,project,zero,sumList]
    omega
  have dom : dominates y (project sel x) := by
    intro j
    have := ge j
    unfold y project
    omega
  have up := (success_spec ..).mpr ((((success_spec ..).mp hit).upward dom).step step)
  exact Bool.noConfusion (up.symm.trans fail)

theorem unary {x : Vec d} (fail : Fails solve sel T M b r z) (e : rule (system T) [p] r a)
    (eq : ∀ j, (z j : Int) = (x j : Int) + a j) : Fails solve sel T M b p x := by
  obtain ⟨u,hu,ge⟩ := dominated solve sel (zero n) ((singles_spec ..).mpr e)
  refine parent fail (a := u) (List.mem_append_left _ hu) (fun j => ?_)
  have h := ge j
  have := eq (sel j)
  simp [zero] at h
  omega

theorem pair {x : Vec d} (fail : Fails solve sel T M b r z)
    (e : rule (system T) [p,s] r a ∨ rule (system T) [s,p] r a)
    (covered : BasisCovers M (s,project sel y))
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) :
    Fails solve sel T M b p x := by
  obtain ⟨⟨t,v⟩,mem,h,dom⟩ := covered
  change t = s at h
  subst t
  obtain ⟨u,hu,ge⟩ := dominated solve sel v ((twins_spec ..).mpr e)
  refine parent fail (a := u) (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨(s,v),mem,hu⟩)) (fun j => ?_)
  have bound : v j ≤ y (sel j) := dom j
  have := ge j
  have := eq (sel j)
  omega

end AckermannBVASS.Siblings
