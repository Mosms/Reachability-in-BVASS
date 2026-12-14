import QECharts
import Coefficients
namespace AckermannBVASS.QE
open LinearBVASS Scheme

theorem input_of_size {P : Presburger n} (h : BitsOk s P) (le : nodes P ≤ i) : Input s i P := by
  induction P generalizing i with
  | le | equal => rw [Input]; exact ⟨h.2,h.1⟩
  | congruent => rw [Input]; exact ⟨h.1.2,h.1.1,h.2⟩
  | and a b ih jh | or a b ih jh =>
    rw [nodes] at le
    cases i with
    | zero => omega
    | succ i => exact ⟨ih h.1 (by omega),jh h.2 (by omega)⟩
  | not _ ih | existsNat _ ih =>
    rw [nodes] at le
    cases i with
    | zero => omega
    | succ i => rw [Input]; exact ih h (by omega)

theorem formula_cost : Elementary id (fun s => limit s s) := by
  have x : Elementary id id := initial fun _ => Nat.le_refl _
  have a := (x.plus (LinearBVASS.fixed 2)).power ((LinearBVASS.fixed 3).power x)
  have b := ((x.plus (LinearBVASS.fixed 5)).plus a).plus (a.power (a.plus (LinearBVASS.fixed 1)))
  exact b.power ((LinearBVASS.fixed 9).power x)

theorem charts_cost : Elementary id (fun s => chartCost (limit s s)) := by
  have x := formula_cost
  have p := (LinearBVASS.fixed 2).power x
  have r := (LinearBVASS.fixed 2).times (((x.plus x).plus (LinearBVASS.fixed 1)).plus
    ((x.plus (x.plus x)).times (((x.plus x).plus x).plus (LinearBVASS.fixed 1))))
  have b := (r.plus (LinearBVASS.fixed 1)).power
    (p.smaller (g := fun s => 2^limit s s-1) (fun _ => Nat.sub_le ..))
  have l := (b.plus (LinearBVASS.fixed 1)).power (x.plus (x.plus x))
  exact ((((x.plus (LinearBVASS.fixed 2)).power x).times l).plus l).plus b

theorem arithmetic_bound :
    ∃ k, ∀ {n s} (P : Presburger n), n ≤ s → nodes P ≤ s → BitsOk s P →
      let L := budget 2 k s
      (∀ x, (Charts.arith P).holds x ↔ P.holds x) ∧ (Charts.arith P).length ≤ L ∧
      ∀ c ∈ Charts.arith P, ChartBound L c := by
  obtain ⟨k,h⟩ := charts_cost
  refine ⟨k,fun {n s} P l a b => ?_⟩
  obtain ⟨u,t⟩ := compile_bound P (input_of_size b a) l
  refine ⟨Charts.correct P,Nat.le_trans u (h s),fun c m => ?_⟩
  obtain ⟨g,q,r⟩ := t c m
  exact ⟨Nat.le_trans g (h s),fun i => Nat.le_trans (q i) (h s),
    fun p hp i => Nat.le_trans (r p hp i) (h s)⟩
end AckermannBVASS.QE
