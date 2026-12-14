import BoxWalk
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}

def keep (d : Nat) : Fin ((d+1)+d) → Fin ((d+1)+(d+1)) :=
  Fin.addCases (Fin.castAdd (d+1)) (fun i => i.succ.natAdd (d+1))

theorem keep_spec (a b : Vec (d+1)) :
    project (keep d) (pack a b) = pack a (fun i : Fin d => b i.succ) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp only [keep,project,Fin.addCases_left,Fin.addCases_right,pack_l,pack_r]

theorem pack_limit {u : Vec d} {v : Vec e} (a : norm u ≤ B) (b : norm v ≤ B) :
    norm (pack u v) ≤ B := by
  apply norm_upper
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [pack_l]; exact Nat.le_trans (norm_covers ..) a
  rw [pack_r]; exact Nat.le_trans (norm_covers ..) b

theorem short_meter (hd : 2 ≤ D) :
    ∃ k, ∀ {s d} {V : OrdinaryVASS d} {p q : Fin V.states} {x y : Vec d}
      {F : Form D ((d+1)+(d+1))}, Width s F → D ≤ s → (d+1)+(d+1) ≤ s →
      PlaneRank.size V ≤ s → norm x ≤ s → norm y ≤ s →
      (∃ m, F.rel (record 0 x) (record m y)) →
      (∀ a b, F.rel a b → Path (meter V).graph p a q b) →
      Inside (s+budget D k s*s) V.graph p x q y := by
  obtain ⟨i,u⟩ := witness_cost (direct D)
  rw [Nat.max_eq_right hd] at u
  obtain ⟨j,g⟩ := (LinearBVASS.fixed 2).power fibre_elem
  refine ⟨j+i,?_⟩
  rintro s d V p q x y F h ds l size nx ny ⟨m,go⟩ back
  let H := fibre (keep d) F (pack (record 0 x) y)
  have a : norm (record 0 x) ≤ s := by
    apply norm_upper
    intro t; refine Fin.cases ?_ (fun r => ?_) t
    · simp [record]
    simpa [record] using Nat.le_trans (norm_covers _ r) nx
  have hit : H.atVec (pack (record 0 x) (record m y)) := by
    apply (fibre_spec ..).mpr
    exact ⟨go,by rw [keep_spec]; simp [record]⟩
  have sz := fibre_size (keep d) ds l (by omega) h _ (pack_limit a ny)
  let solve := Family.solver (d := (d+1)+(d+1)) (pathsWithClock D)
  obtain ⟨z,r⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec solve H).mpr ⟨_,hit⟩)
  have small : norm z ≤ budget D (j+i) s := by
    apply Nat.le_trans (u sz.size r)
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (g s) (mono hd (Nat.le_refl _) (Nat.le_refl _)))
  obtain ⟨v,w,rfl⟩ := splitVec (d := d+1) (e := d+1) z
  obtain ⟨e,t⟩ := (fibre_spec ..).mp (Height.witness_sound _ _ r)
  rw [keep_spec,pack_eq] at t
  obtain ⟨rfl,rfl⟩ := t
  have lim : w 0 ≤ budget D (j+i) s := by
    simpa only [pack_r] using Nat.le_trans (norm_covers _ ((0 : Fin (d+1)).natAdd (d+1))) small
  have res := (meter_back (n := s) (back _ _ e) size (fun i => by
    simpa [record] using Nat.le_trans (norm_covers _ i) nx)).2
  have up : ∀ {p x q y B M}, Inside B V.graph p x q y → B ≤ M → Inside M V.graph p x q y := by
    intro p x q y B M t u
    induction t with
    | nil n => exact .nil (Nat.le_trans n u)
    | cons n e _ ih => exact .cons (Nat.le_trans n u) e ih
  simpa [record] using up res (Nat.add_le_add_left (Nat.mul_le_mul_right s lim) s)

end AckermannBVASS.ClockTM
