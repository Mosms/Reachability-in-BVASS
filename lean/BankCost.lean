import SpanSize
namespace AckermannBVASS.Joint
open PlaneRank UnaryPrune LinearBVASS Small

structure Instance where
  d : Nat
  V : OrdinaryVASS d
  p : Fin V.states
  w : Effect d
  b : CycleBank V.edge p V.generators w
  period : b.period ≤ periodLimit V w
  body : ∀ i, (b.body i).length ≤ bodyLimit V w

namespace Instance
def input (z : Instance) := z.d + size z.V + edgeMagnitude z.w

theorem dim : Elementary input d := initial (by intro z; unfold input; omega)
theorem states : Elementary input (fun z => z.V.states) := initial (by intro z; unfold input PlaneRank.size; omega)
theorem weight : Elementary input (fun z => W z.V) := initial (by intro z; unfold input PlaneRank.size; omega)
theorem edges : Elementary input (fun z => z.V.edges.length) :=
  initial (by intro z; unfold input PlaneRank.size; omega)
theorem drift : Elementary input (fun z => edgeMagnitude z.w) :=
  initial (by intro z; unfold input; omega)

theorem cycles : Elementary input (fun z => z.V.shortCycles.length) := by
  apply (states.times ((edges.plus (LinearBVASS.fixed 1)).power states)).smaller
  intro z
  have a := Flat.number_words (z.V.edges.map Edge.update) z.V.states
  rw [List.length_map] at a
  apply Nat.le_trans (flat_bound _ _ (n := (z.V.edges.length+1)^z.V.states) ?_)
  · simp
  intro i
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) a

theorem exponent : Elementary input (fun z => 2^z.d-1) :=
  ((LinearBVASS.fixed 2).power dim).smaller (fun _ => Nat.sub_le ..)

macro "elem_bank" : tactic =>
  `(tactic| repeat' first | assumption | apply dim | apply states | apply weight | apply drift | apply cycles | apply exponent | apply LinearBVASS.fixed | apply Elementary.plus | apply Elementary.times | apply Elementary.power)

theorem factors : Elementary input (fun z => factor z.V.generators) := by
  refine Elementary.smaller ?_ (fun z => factor_bound (generator_abs z.V))
  elem_bank

theorem weights : Elementary input (fun z => weightLimit z.V.generators z.w) := by
  refine Elementary.smaller ?_ (fun z => weights_bound (generator_abs z.V) (edge_abs_le z.w))
  elem_bank

theorem adjust : Elementary input (fun z => correction z.V) := by
  have f := factors
  unfold correction tourSize
  elem_bank

theorem limit : Elementary input (fun z => periodLimit z.V z.w) :=
  (adjust.plus (LinearBVASS.fixed 1)).times weights

theorem bodies : Elementary input (fun z => bodyLimit z.V z.w) := by
  have a := adjust
  have b := limit
  unfold bodyLimit tourSize
  elem_bank

theorem kinds : Elementary input (fun z => z.V.shortCycles.length+z.V.shortCycles.length+1) :=
  (cycles.plus cycles).plus (LinearBVASS.fixed 1)

theorem buffer : Elementary input (fun z => z.b.buffer) := by
  apply ((LinearBVASS.fixed 3).times (kinds.times (bodies.times weight))).smaller
  intro z
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (sum_map _ _ (n := bodyLimit z.V z.w * W z.V) ?_)
  · simp
  intro i _
  exact Nat.le_trans (mass_le (z.b.closed i)) (Nat.mul_le_mul_right _ (z.body i))

theorem bank_len : Elementary input (fun z =>
    ((List.finRange _).map fun i => (z.b.body i).length).sum) := by
  apply (kinds.times bodies).smaller
  intro z
  have h := sum_map (List.finRange _) (fun i => (z.b.body i).length)
    (n := bodyLimit z.V z.w) (fun i _ => z.body i)
  simpa using h
end Instance
end AckermannBVASS.Joint
