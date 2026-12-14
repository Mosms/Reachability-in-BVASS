import GeometricCost
namespace AckermannBVASS.Joint.PlaneRank
open LinearBVASS Scheme

def resultSize (V : OrdinaryVASS d) (k : Nat) :=
  (boundedWords (blocks V k) k).length * (k * perBlock d k + (d*2+1) + 1 + 1) + 2 +
    2*(1+k*(2*(k*UnaryPrune.W V)))

abbrev LowGraph (d : Nat) := {V : OrdinaryVASS d // Rank V 2}
def lowSize (V : LowGraph d) := size V.val
def lengthOf (V : LowGraph d) := (geometric V.val V.property).val

theorem result_cost (d : Nat) :
    Elementary lowSize (fun V : LowGraph d => resultSize V.val (lengthOf V)) := by
  obtain ⟨k,h⟩ := uniform d
  have K : Elementary (@lowSize d) lengthOf := ⟨k,fun V => h V.val V.property⟩
  have W : Elementary (@lowSize d) (fun V => UnaryPrune.W V.val) :=
    initial (by intro V; unfold lowSize size; omega)
  have E : Elementary (@lowSize d) (fun V => V.val.edges.length) :=
    initial (by intro V; unfold lowSize size; omega)
  have B : Elementary (@lowSize d) (fun V => (blocks V.val (lengthOf V)).length) :=
    (((E.plus (LinearBVASS.fixed 1)).power K).times (LinearBVASS.fixed 2)).smaller
      (fun _ => Flat.block_length ..)
  have L : Elementary (@lowSize d) (fun V =>
      (boundedWords (blocks V.val (lengthOf V)) (lengthOf V)).length) :=
    ((B.plus (LinearBVASS.fixed 1)).power K).smaller (fun _ => Flat.number_words ..)
  unfold resultSize perBlock
  poly_bound

theorem output_bound (d : Nat) :
    ∃ k, ∀ (V : OrdinaryVASS d) (r : Rank V 2) (p q : Fin V.states) {n : Nat} (i o : Fin d → Fin n),
      let t : PathTest n := ⟨d,V,p,q,i,o⟩
      let P := eliminate t (geometric V r).val
      (∀ x, P.holds x ↔ t.holds x) ∧ ∃ M ≤ budget 2 k (size V), nodes P ≤ M ∧ BitsOk M P := by
  obtain ⟨k,h⟩ := result_cost d
  refine ⟨k,fun V r p q n i o => ?_⟩
  let t : PathTest n := ⟨d,V,p,q,i,o⟩
  let b := (geometric V r).val
  refine ⟨eliminate_spec t b (geometric V r).property,?_⟩
  have small := eliminate_nodes t b
  have mag := limit_coeff t b
  let M := 2*(1+b*(2*(b*UnaryPrune.W V)))
  have a : nodes (eliminate t b) + M ≤ resultSize V b := by
    apply Nat.add_le_add_right
    exact Nat.le_trans small (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (List.length_filter_le ..)) _)
  refine ⟨nodes (eliminate t b) + M,Nat.le_trans a (h ⟨V,r⟩),Nat.le_add_right ..,?_⟩
  suffices up : ∀ {r : Nat} (P : Presburger r) {b c : Nat}, BitsOk b P → b ≤ c → BitsOk c P from
    up _ mag (Nat.le_add_left ..)
  intro ar P
  induction P with
  | le | equal => exact fun h e => SmallTerm.up h e
  | congruent => exact fun h e => ⟨SmallTerm.up h.1 e,Nat.le_trans h.2 e⟩
  | and _ _ ih jh | or _ _ ih jh => exact fun h e => ⟨ih h.1 e,jh h.2 e⟩
  | not _ ih | existsNat _ ih => exact fun h e => ih h e

end AckermannBVASS.Joint.PlaneRank
