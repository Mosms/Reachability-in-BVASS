import GraphSize
namespace AckermannBVASS.Joint.PlaneRank
open LinearBVASS

structure Input (d : Nat) where
  graph : OrdinaryVASS d
  n : Nat
  ok : Room graph n

namespace Input

theorem states : Elementary (@n d) (fun z => z.graph.states) := initial fun z => z.ok.states

theorem edges : Elementary (@n d) (fun z => z.graph.edges.length) := by
  have a : Elementary (@n d) n := initial fun _ => Nat.le_refl _
  have b := a.plus (LinearBVASS.fixed 1)
  exact (a.times ((b.times b).power (a.smaller (g := fun z => z.n-z.graph.states)
    (fun _ => Nat.sub_le ..)))).smaller (fun z => z.ok.count)

theorem weight : Elementary (@n d) (fun z => UnaryPrune.W z.graph) :=
  ((LinearBVASS.fixed 1).plus (edges.times (initial (f := n) (fun _ => Nat.le_refl _)))).smaller
    (fun z => Nat.add_le_add_left (sum_map _ _ z.ok.mag) _)

theorem ticket : Elementary (@n d) (fun z => fare z.graph) := by
  apply ((((edges.plus (LinearBVASS.fixed 1)).power states).times
    (states.times (initial (f := n) (fun _ => Nat.le_refl _))))).smaller
  intro z
  have h := Flat.number_words (z.graph.edges.map Edge.update) z.graph.states
  rw [List.length_map] at h
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h)
  apply sum_map
  intro w m
  obtain ⟨l,g⟩ := (boundedWords_correct ..).mp m
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  apply sum_map
  intro a h
  obtain ⟨e,r,rfl⟩ := List.mem_map.mp (g a h)
  exact z.ok.mag e r

theorem loop : Elementary (@n d) (fun z => loopLength z.graph) :=
  ((LinearBVASS.fixed 2).times (Flat.rays_cost states weight)).plus (LinearBVASS.fixed 2)

theorem grow {f : Input d → Nat} (h : Elementary n f) (k : Nat) :
    Elementary n (fun z => iterate (enlarge z.graph) k (f z)) := by
  induction k generalizing f with
  | zero => exact h
  | succ k ih =>
    have t := h.plus weight
    exact ih (t.plus (ticket.plus (ticket.times (t.plus ticket))))

theorem strip : Elementary (@n d) (fun z => width z.graph (buffer z.graph)) :=
  (grow (loop.times weight) d).plus weight

theorem unit {f : Input d → Nat} (h : Elementary n f) :
    Elementary n (fun z => unitSize z.graph (f z)) := by
  have s := states (d := d)
  have b := strip (d := d)
  have l := loop (d := d)
  unfold unitSize total amount
  poly_bound

def bound (z : Input d) := 2*fare z.graph + width z.graph (buffer z.graph)
def child (z : Input (d+1)) :=
  z.graph.states*(z.bound+1) + z.graph.edges.length*((z.bound+1)*(z.bound+1)) +
    (1+z.graph.edges.length*((z.bound+1)*(z.bound+1))*(d*UnaryPrune.W z.graph))

theorem child_cost : Elementary n (@child d) := by
  have s := states (d := d+1)
  have b := strip (d := d+1)
  have t := ticket (d := d+1)
  have e := edges (d := d+1)
  have w := weight (d := d+1)
  unfold child bound
  poly_bound

theorem fits (z : Input (d+1)) (i : Fin (d+1)) (le : B ≤ z.bound) :
    size (z.graph.projectBounded i B) ≤ z.child := by
  have h := Nat.succ_le_succ le
  have e := Nat.mul_le_mul_left z.graph.edges.length (Nat.mul_le_mul h h)
  exact Nat.le_trans (projected_size ..) (Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left _ h) e) (Nat.add_le_add_left (Nat.mul_le_mul_right _ e) _))

end Input
end AckermannBVASS.Joint.PlaneRank
