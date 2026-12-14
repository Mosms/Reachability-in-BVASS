import BoxPlane
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}

theorem path_bound_at_dimension_plus_one (hd : 1 ≤ D) :
    ∃ k, ∀ {s}, D ≤ s → PathBound D s s (budget (D+1) k s) := by
  obtain ⟨k,h⟩ := path_bound_of_step_counter hd
  obtain ⟨i,a⟩ := room_elem
  have el : Elementary id (fun s : Nat => s+s*s) := by
    have t : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
    exact t.plus (t.times t)
  obtain ⟨j,b⟩ := el
  refine ⟨i+k+j,?_⟩
  intro s ds d V g u p q x y nx ny r
  apply (h ds V g u nx ny r).up
  let m := budget (D+1) k (meterRoom s)
  have w : meterRoom s ≤ m := LinearBVASS.grow ..
  apply Nat.le_trans (Nat.add_le_add w (Nat.mul_le_mul_left m w))
  apply Nat.le_trans (b m)
  unfold budget
  rw [iterate_add (F _) (i+k) j,iterate_add (F _) i k]
  exact mono (by omega) (Nat.le_refl _) (mono (Nat.le_refl _) (Nat.le_refl _)
    (Nat.le_trans (a s) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))))

theorem path_bound_at_twice_dimension_minus_two (hd : 2 ≤ D) :
    ∃ k, ∀ {s}, D ≤ s → PathBound D s s (budget (2*D-2) k s) := by
  by_cases e : D = 2
  · subst D
    obtain ⟨i,a⟩ := path_bound_at_dimension_plus_one (D := 1) (by decide)
    obtain ⟨j,b⟩ := two_dimensional_path_bound
    refine ⟨i+j,?_⟩
    intro s ds d V g u p q x y nx ny r
    by_cases l : d = 2
    · subst d; exact (b u nx ny r).up (mono (by decide) (by omega) (Nat.le_refl _))
    exact (a (by omega : 1 ≤ s) V (by omega) u nx ny r).up (mono (by decide) (by omega) (Nat.le_refl _))
  obtain ⟨i,a⟩ := path_bound_at_dimension_plus_one (D := D) (by omega)
  refine ⟨i,?_⟩
  intro s ds d V g u p q x y nx ny r
  exact (a ds V g u nx ny r).up (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))

theorem Cut.up (h : Cut B M F x) (a : B ≤ K) (b : M ≤ N) : Cut K N F x := by
  obtain ⟨c,m,y,l,f,g,u⟩ := h
  exact ⟨c,m,y,Nat.le_trans l a,f,g,fun t v => (u t v).up b⟩

theorem formula_cut_of_sat (hd : 2 ≤ D) :
    ∃ k, ∀ {s d} {F : Form D d} {x : Vec d},
      Width s F → D ≤ s → d ≤ s → norm x ≤ s → F.atVec x →
      Cut (budget (2*D-2) k s) (budget (2*D-2) k s) F x := by
  obtain ⟨i,f⟩ := cut_bound hd
  obtain ⟨j,g⟩ := path_bound_at_twice_dimension_minus_two hd
  refine ⟨i+j,?_⟩
  intro s d F x w ds e nx m
  have a : s ≤ budget D i s := LinearBVASS.grow ..
  have b : PathBound D (budget D i s) (budget D i s) (budget (2*D-2) j (budget D i s)) := g (Nat.le_trans ds a)
  have c := f (M := budget (2*D-2) j (budget D i s)) w e nx m (fun {_} V l u => b V l (Nat.le_trans u a))
  apply c.up (mono (by omega) (by omega) (Nat.le_refl _))
  unfold budget; rw [iterate_add _ i j]
  exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))

end AckermannBVASS.ClockTM
