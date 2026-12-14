import LiftCache
namespace AckermannBVASS.Siblings
open Rows
variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)

def mass (L : List (Mark q n)) :=
  ((graph solve sel T L).edges.map fun e => edgeMagnitude e.update).sum

def sideMass (z : Mark q n) :=
  ((reverse solve sel (twins T z.1) z.2).map fun e => edgeMagnitude e.update).sum

theorem mass_append (L M : List (Mark q n)) :
    mass solve sel T (L++M) = mass solve sel T M + (L.map (sideMass solve sel T)).sum := by
  induction L with
  | nil => simp
  | cons z L ih =>
    unfold mass graph at *
    simp only [List.cons_append,List.flatMap_cons,List.map_append,List.sum_append] at ih ⊢
    rw [List.map_cons,List.sum_cons]
    unfold sideMass at *
    omega

theorem mass_partition (L M : List (Mark q n)) (P : Mark q n → Bool) :
    mass solve sel T (L.filter (fun z => !P z) ++ (L.filter P ++ M)) =
      mass solve sel T (L++M) := by
  have add : ((L.filter P).map (sideMass solve sel T)).sum +
      ((L.filter fun z => !P z).map (sideMass solve sel T)).sum =
      (L.map (sideMass solve sel T)).sum := by
    induction L with
    | nil => simp
    | cons z L ih => cases h : P z <;> simp [h] <;> omega
  rw [mass_append,mass_append,mass_append,Nat.add_assoc,add]
end AckermannBVASS.Siblings
