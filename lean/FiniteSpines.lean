import JointSolver
import RankOne
namespace AckermannBVASS.Executable
open Rank Rows Inventory Siblings
variable (solve : Unary.Solver D d) (T : Table D d q)

def graph (k : Nat) : OrdinaryVASS d :=
  ⟨q,(lifted T k).flatMap fun r =>
    ((boxVectors k d).filter (query solve r.label)).map fun x =>
      ⟨r.edge.source,r.edge.target,addEffect r.edge.update (intVec x)⟩⟩

theorem included {p r : Fin q} (e : (graph solve T k).edge p r a) :
    short T k p r a := by
  obtain ⟨u,m,h⟩ := List.mem_flatMap.mp e
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
  exact (lifted_spec ..).mp ⟨u,m,rfl,rfl,x,(query_spec ..).mp (List.mem_filter.mp hx).2,rfl⟩

theorem extendsWalk {p r : Fin q} (t : EffectWalk (graph solve T k).edge p r w) :
    EffectWalk (short T k) p r w := by
  induction t with
  | nil => exact .nil
  | cons e _ ih => exact .cons (included solve T e) ih

theorem boundLabel {p r : Fin q}
    (e : rule (system T) [p] r a) :
    ∃ N, ∀ l ≥ N, (graph solve T l).edge p r a := by
  obtain ⟨t,mem,h,g,x,hx,rfl⟩ := (singles_spec ..).mpr e
  refine ⟨norm x,fun l le => ?_⟩
  have m : t ∈ lifted T l := List.mem_append_left _ mem
  exact List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨x,List.mem_filter.mpr
    ⟨(boxVectors_correct ..).mpr (fun j => Nat.le_trans (norm_covers x j) le),
      (query_spec ..).mpr hx⟩,by simp [h,g]; rfl⟩⟩

theorem eventuallyEdge {p r : Fin q} (e : Tail.edge T p r a) :
    ∃ N, ∀ k ≥ N, (graph solve T k).edge p r a := by
  rcases e with h | ⟨s,b,y,slot,side,rfl⟩
  · exact boundLabel solve T h
  obtain ⟨u,mem,h,g,x,hx,rfl⟩ := (twins_spec ..).mpr slot
  obtain ⟨t,rt,vt⟩ := Rank.sound (fun _ _ h => h) side
  refine ⟨max (norm (add x y)) t.height,fun k le => ?_⟩
  let v := joinSide (Height.roots T k s) u
  have m : v ∈ lifted T k := List.mem_append_right _
    (List.mem_flatMap.mpr ⟨s,List.mem_finRange _,List.mem_map.mpr ⟨u,mem,rfl⟩⟩)
  have hit : v.label.atVec (add x y) := by
    simp only [v,joinSide,Relations.Form.post_spec,Relations.Form.action_spec]
    exact ⟨x,hx,y,(Height.roots_spec ..).mpr ⟨t,rt,vt,by omega⟩,fun j => by simp [add]⟩
  refine List.mem_flatMap.mpr ⟨v,m,List.mem_map.mpr ⟨add x y,List.mem_filter.mpr
    ⟨(boxVectors_correct ..).mpr (fun j => Nat.le_trans (norm_covers _ j) (by omega)),
      (query_spec ..).mpr hit⟩,?_⟩⟩
  simp only [v,joinSide,h,g]
  congr 1
  funext j
  simp [addEffect,intVec,add,Int.add_assoc]

theorem eventuallyWalk {p r : Fin q} (t : EffectWalk (Tail.edge T) p r w) :
    ∃ N, ∀ k ≥ N, EffectWalk (graph solve T k).edge p r w := by
  induction t with
  | nil => exact ⟨0,fun _ _ => .nil⟩
  | cons e _ ih =>
    obtain ⟨a,h⟩ := eventuallyEdge solve T e
    obtain ⟨b,g⟩ := ih
    exact ⟨max a b,fun k le => .cons (h _ (by omega)) (g _ (by omega))⟩

def rootsAt (p : Fin q) (x : Vec d) (k : Nat) := query solve (Height.roots T k p) x

theorem roots_spec (p : Fin q) (x : Vec d) (k : Nat) :
    rootsAt solve T p x k = true ↔ Height.small (system T) k p x := by
  rw [rootsAt,query_spec,Height.roots_spec]

theorem eventualRoot (h : Reach (system T) p x) :
    ∃ N, ∀ k ≥ N, rootsAt solve T p x k = true := by
  obtain ⟨t,rt,vt⟩ := h
  exact ⟨t.height,fun _ le => (roots_spec ..).mpr ⟨t,rt,vt,le⟩⟩

end AckermannBVASS.Executable
