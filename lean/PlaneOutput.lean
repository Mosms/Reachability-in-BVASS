import EncodeCost
namespace AckermannBVASS.Flat
open LinearBVASS Scheme

def size (V : OrdinaryVASS 2) := V.states + UnaryPrune.W V + V.edges.length
def output (V : OrdinaryVASS 2) :=
  let k := limit V
  (candidates V).length * (k * perBlock 2 k + (2*2+1) + 1 + 1) + 2 +
    2*(1+k*(2*(k*UnaryPrune.W V)))

theorem cost : Elementary size output := by
  have N : Elementary size (fun V => V.states) := initial (by intro v; unfold size; omega)
  have W : Elementary size UnaryPrune.W := initial (by intro v; unfold size; omega)
  have E : Elementary size (fun V => V.edges.length) := initial (by intro v; unfold size; omega)
  have K := limit_cost (V := id) N W
  have L := enumeration (V := id) N W E
  have two : Elementary size (fun _ => 2) := LinearBVASS.fixed 2
  have one' : Elementary size (fun _ => 1) := LinearBVASS.fixed 1
  have block := (two.times ((K.plus one').times (LinearBVASS.fixed (2*2+2)))).plus
    (LinearBVASS.fixed 7)
  exact ((L.times ((((K.times block).plus (LinearBVASS.fixed (2*2+1))).plus one').plus one')).plus two).plus
    (two.times (one'.plus (K.times (two.times (K.times W)))))

theorem output_bound :
    ∃ k, ∀ (V : OrdinaryVASS 2) (p q : Fin V.states) {n : Nat} (i o : Fin 2 → Fin n),
      ∃ M ≤ budget 2 k (size V), nodes (formula V p q i o) ≤ M ∧
        BitsOk M (formula V p q i o) := by
  obtain ⟨k,h⟩ := cost
  refine ⟨k,fun V p q n i o => ?_⟩
  let t : PathTest n := ⟨2,V,p,q,i,o⟩
  have small := eliminate_nodes t (limit V)
  have mag := limit_coeff t (limit V)
  let M := 2*(1+limit V*(2*(limit V*UnaryPrune.W V)))
  have a : nodes (formula V p q i o) + M ≤ output V := by
    apply Nat.add_le_add_right
    exact Nat.le_trans small (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (List.length_filter_le ..)) _)
  refine ⟨nodes (formula V p q i o) + M,Nat.le_trans a (h V),Nat.le_add_right ..,?_⟩
  suffices up : ∀ {r : Nat} (P : Presburger r) {b c : Nat}, BitsOk b P → b ≤ c → BitsOk c P from
    up _ mag (Nat.le_add_left ..)
  intro r P
  induction P with
  | le | equal => exact fun h e => SmallTerm.up h e
  | congruent => exact fun h e => ⟨SmallTerm.up h.1 e,Nat.le_trans h.2 e⟩
  | and _ _ ih jh | or _ _ ih jh => exact fun h e => ⟨ih h.1 e,jh h.2 e⟩
  | not _ ih | existsNat _ ih => exact fun h e => ih h e
end AckermannBVASS.Flat
