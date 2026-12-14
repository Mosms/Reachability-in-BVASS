import BoxScheme
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}
open Scheme Invariant

open PlaneRank
theorem Inside.up {G : Graph Q d} (h : Inside B G p' x q' y) (l : B ≤ M) : Inside M G p' x q' y := by
  induction h with
  | nil n => exact .nil (Nat.le_trans n l)
  | cons n e _ ih => exact .cons (Nat.le_trans n l) e ih
set_option maxHeartbeats 500000

theorem scheme_size {X : Type} {s : X → Nat} {V : X → OrdinaryVASS d} {k : X → Nat}
    (E : Elementary s (fun x => (V x).edges.length))
    (W : Elementary s (fun x => UnaryPrune.W (V x))) (K : Elementary s k) :
    Elementary s (fun x => resultSize (V x) (k x)) := by
  have B : Elementary s (fun x => (blocks (V x) (k x)).length) :=
    (((E.plus (LinearBVASS.fixed 1)).power K).times (LinearBVASS.fixed 2)).smaller
      (fun _ => Flat.block_length ..)
  have L : Elementary s (fun x => (boundedWords (blocks (V x) (k x)) (k x)).length) :=
    ((B.plus (LinearBVASS.fixed 1)).power K).smaller (fun _ => Flat.number_words ..)
  unfold resultSize perBlock
  poly_bound

theorem meter_cost :
    Elementary (@PlaneRank.size 2) (fun V => resultSize (meter V) (Flat.limit V)) := by
  have n : Elementary (@PlaneRank.size 2) (fun V => V.states) :=
    LinearBVASS.initial (by intro V; unfold PlaneRank.size; omega)
  have w : Elementary (@PlaneRank.size 2) UnaryPrune.W :=
    LinearBVASS.initial (by intro V; unfold PlaneRank.size; omega)
  have K := Flat.limit_cost (V := id) n w
  have E : Elementary (@PlaneRank.size 2) (fun V => (meter V).edges.length) := by
    apply LinearBVASS.initial; intro V; simp [meter]; unfold PlaneRank.size; omega
  have W : Elementary (@PlaneRank.size 2) (fun V => UnaryPrune.W (meter V)) := by
    have r : Elementary (@PlaneRank.size 2) (fun V => PlaneRank.size V + 2) :=
      (LinearBVASS.initial fun _ => Nat.le_refl _).plus (LinearBVASS.fixed 2)
    apply (room_elem.compose (p := fun V => PlaneRank.size V + 2) r).smaller
    intro V
    have a := meter_size (V := V) (s := PlaneRank.size V + 2) (by omega) (by omega)
    unfold meterRoom
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans a (by omega))
  exact scheme_size (V := meter) (k := Flat.limit) E W K

theorem flat_width (V : OrdinaryVASS d) (p q : Fin V.states) (K : Nat) :
    Width (resultSize V K+(d+d)+2) (flatRel V p q K) := by
  let t : PathTest (d+d) := ⟨d,V,p,q,Fin.castAdd d,Fin.natAdd d⟩
  have h : Sized (resultSize V K) (eliminate t K) :=
    ⟨Nat.le_trans (eliminate_nodes ..) (Nat.le_trans (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (List.length_filter_le ..)) _) (Nat.le_add_right ..)),
      (limit_coeff ..).up (Nat.le_add_left ..)⟩
  refine ⟨Nat.one_le_two_pow,?_⟩
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨by simp [Initial],Nat.zero_le _,by dsimp; omega,by omega,h.up (by omega)⟩

theorem two_dimensional_path_bound :
    ∃ k, ∀ {s} {V : OrdinaryVASS 2} {p q : Fin V.states} {x y : Vec 2},
      PlaneRank.size V ≤ s → norm x ≤ s → norm y ≤ s → Path V.graph p x q y →
      Inside (budget 2 k s) V.graph p x q y := by
  obtain ⟨i,h⟩ := short_meter (D := 2) (by decide)
  obtain ⟨j,g⟩ := meter_cost
  let size := fun s => budget 2 j s + 8 + s
  have z : Elementary id size :=
    ((show Elementary id (budget 2 j) from ⟨j,fun _ => Nat.le_refl _⟩).plus (LinearBVASS.fixed 8)).plus
      (LinearBVASS.initial fun _ => Nat.le_refl _)
  have u : Elementary id (fun s => budget 2 i (size s)) :=
    (show Elementary id (budget 2 i) from ⟨i,fun _ => Nat.le_refl _⟩).compose (p := size) z
  obtain ⟨k,t⟩ := z.plus (u.times z)
  refine ⟨k,?_⟩
  intro s V p q x y a nx ny e
  have b : resultSize (meter V) (Flat.limit V) ≤ budget 2 j s := Nat.le_trans (g V) (mono (Nat.le_refl _) (Nat.le_refl _) a)
  have w := flat_width (meter V) p q (Flat.limit V)
  have r := h (w.up (t := size s) (by unfold size; omega)) (by unfold size; omega)
    (by unfold size; omega) (V := V) (p := p) (q := q) (x := x) (y := y) (by unfold size; omega)
    (by unfold size; omega) (by unfold size; omega) (flat_meter (Flat.complete V) e) (fun _ _ => flat_sound)
  exact Inside.up r (t s)

end AckermannBVASS.ClockTM
