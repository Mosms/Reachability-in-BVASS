import BoxMeter
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}

def meterRoom (s : Nat) := 1+2*(s+s+(1+s*((s+1)*(s+1)))+s+2)

theorem room_elem : Elementary id meterRoom := by
  have a : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold meterRoom; elem_nat

theorem path_bound_of_step_counter (hd : 1 ≤ D) :
    ∃ k, ∀ {s}, D ≤ s → PathBound D s s (meterRoom s+budget (D+1) k (meterRoom s)*meterRoom s) := by
  obtain ⟨k,h⟩ := short_meter (D := D+1) (by omega)
  refine ⟨k,?_⟩
  intro s ds d V l a p q x y nx ny r
  let u := s+s+(1+s*((s+1)*(s+1)))+s+2
  have v : PlaneRank.size (meter V) ≤ u :=
    Nat.le_trans (meter_size a (by omega)) (by unfold u; omega)
  have t : D+1 ≤ u := by unfold u; omega
  have g : d+1 ≤ D+1 := by omega
  have size := path_width v g t p q
  have e : 1+u+u = meterRoom s := by unfold meterRoom u; omega
  rw [e] at size
  apply h size (by omega) (by omega) (by omega) (by omega) (by omega)
  · obtain ⟨m,b⟩ := meter_forward r 0
    exact ⟨m,(path_spec ..).mpr b⟩
  exact fun _ _ => (path_spec ..).mp

end AckermannBVASS.ClockTM
