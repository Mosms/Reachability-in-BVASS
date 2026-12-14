import ProjectRank
import Planar.Paths.Deep
import UnaryPrune
import Schemes
namespace AckermannBVASS.Flat
open Planar.Paths
def pair (a : Effect 2) : Plane.Vec := (a 0,a 1)
def vec (z : Plane.Vec) : Effect 2 := fun i => if i = 0 then z.1 else z.2

theorem undo (a : Effect 2) : vec (pair a) = a := by
  funext i
  have e : i = 0 ∨ i = 1 := by omega
  rcases e with rfl | rfl <;> rfl

variable (V : OrdinaryVASS 2)
def graph : Plane.Graph (Fin V.states) := fun p a q => V.edge p q (vec a)

theorem bounded : Strip.Bounded (graph V) (UnaryPrune.W V) := by
  intro p z q h
  have m : edgeMagnitude (vec z) ≤ (V.edges.map fun e => edgeMagnitude e.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨⟨p,q,vec z⟩,h,rfl⟩)
  have a : z.1.natAbs ≤ edgeMagnitude (vec z) := edge_abs_le (vec z) 0
  have b : z.2.natAbs ≤ edgeMagnitude (vec z) := edge_abs_le (vec z) 1
  unfold UnaryPrune.W
  omega

theorem send {p q : Fin V.states} (walk : EffectWalk V.edge p q w) (t : Trace x w y) :
    Nonempty (Contraction.Path (Plane.Step (graph V)) (p,pair x) (q,pair y)) := by
  induction walk generalizing x with
  | nil => cases t; exact ⟨.nil _⟩
  | @cons p q a r w h _ ih =>
    cases t with
    | cons start rest =>
      obtain ⟨u⟩ := ih rest
      have h' : graph V p (pair a) q := by unfold graph; rw [undo]; exact h
      exact ⟨.cons (pair a) ⟨h',rfl,⟨start 0,start 1⟩,
        rest.start_nonneg 0,rest.start_nonneg 1⟩ u⟩

theorem back {p q : Fin V.states} (t : Contraction.Path (graph V) p q) :
    EffectWalk V.edge p q (t.word.map vec) := by
  induction t with
  | nil => exact .nil
  | cons a h _ ih => exact .cons h ih

theorem nn (h : Plane.nonneg z) : ∀ i, 0 ≤ vec z i := by
  intro i
  unfold vec
  split
  · exact h.1
  · exact h.2

theorem trace (t : Plane.Executes x w y) : Trace (vec x) (w.map vec) (vec y) := by
  induction t with
  | nil h => exact .nil (nn h)
  | @cons u a w v h _ ih =>
    have e : vec (Plane.add u a) = addEffect (vec u) (vec a) := by
      funext i; by_cases eq : i = 0 <;> simp [vec,addEffect,Plane.add,eq]
    rw [e] at ih
    exact .cons (nn h) ih
end AckermannBVASS.Flat
