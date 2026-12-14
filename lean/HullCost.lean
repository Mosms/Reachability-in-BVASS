import TreeScan
import SmallBank
namespace AckermannBVASS.Scheme
theorem Sized.bind {P : Presburger (n+m)} (h : Sized b P) :
    Sized (b+m) (Presburger.bind n m P) := by
  induction m generalizing b with
  | zero => exact h
  | succ m ih =>
    rw [Presburger.bind,show b+(m+1) = b+1+m by omega]
    exact ih ⟨Nat.succ_le_succ h.1,h.2.up (Nat.le_succ _)⟩
end AckermannBVASS.Scheme
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme Invariant PlaneRank LinearBVASS

theorem envelope_size (H : Fin m → Effect d) (i j : Fin d → Fin n) (g : Effect d)
    (a : ∀ u t, (H u t).natAbs ≤ s) (b : ∀ t, (g t).natAbs ≤ s) :
    Sized (d*2+1+s+2+m) (envelope H i j g) := by
  apply Sized.bind
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros
  apply allOk
  intro t _
  have l : SmallTerm s (⟨renameRow _ (fun u => H u t) (leftVars n),-g t⟩ : AffineTerm (n+m)) :=
    ⟨by simp; exact b t,rename_row (a := fun u => H u t) (fun u => a u t)
      (fun _ _ e => Fin.ext (congrArg (@Fin.val (n+m)) e))⟩
  exact ((l.addTerms (coord_term _)).addTerms (coord_term _).neg).up (by omega)

theorem cycle_count (V : OrdinaryVASS d) :
    V.shortCycles.length ≤ V.states*((V.edges.length+1)^V.states) := by
  have a := Flat.number_words (V.edges.map Edge.update) V.states
  rw [List.length_map] at a
  apply Nat.le_trans (flat_bound _ _ (n := (V.edges.length+1)^V.states) ?_)
  · simp
  intro i
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) a

def hullSize (D s : Nat) := D*2+1+s*s+2+s*((s+1)^s)

theorem make_size (V : OrdinaryVASS d) (ok : Rank V r) (p q : Fin V.states)
    (i j : Fin d → Fin n) (hd : d ≤ D) (le : PlaneRank.size V ≤ s) :
    Sized (hullSize D s) (make V ok p q i j).guard := by
  unfold make
  split
  · rename_i e
    let w := route V q p ((strong_spec ..).mp e)
    unfold PlaneRank.size at le
    have st : V.states ≤ s := by omega
    have wt : UnaryPrune.W V ≤ s := by omega
    have ed : V.edges.length+1 ≤ s+1 := by omega
    have ret (t) : (wordEffect w.val t).natAbs ≤ V.states*UnaryPrune.W V :=
      Nat.le_trans (wordEffect_abs_le _ t) (Nat.le_trans (PlaneRank.mass_le w.property.2)
        (Nat.mul_le_mul_right _ w.property.1))
    apply (envelope_size _ i j _ (generator_abs V) ret).up
    have c : V.shortCycles.length ≤ s*((s+1)^s) := Nat.le_trans (cycle_count V) (Nat.mul_le_mul st
      (Nat.le_trans (Nat.pow_le_pow_left ed _) (Nat.pow_le_pow_right (Nat.succ_pos _) st)))
    have := Nat.mul_le_mul st wt
    unfold hullSize; omega
  · exact ⟨show 1 ≤ _ from by unfold hullSize; omega,Nat.zero_le _,fun _ => Nat.zero_le _⟩

def guarded (P : Presburger n) (A : List (Atom n)) :=
  P.and (.all (A.map fun a => (rule a).guard))

theorem guarded_size {P : Presburger n} {A : List (Atom n)} (h : Initial D s A)
    (l : A.length ≤ s) (g : Sized s P) : Sized (s+(s*(hullSize D s+1)+1+hullSize D s)+1)
      (guarded P A) := by
  have a (t : Atom n) (m : t ∈ A) : Sized (hullSize D s) (rule t).guard :=
    make_size _ t.valid _ _ _ _ (h t m).1 (h t m).2
  apply g.join
  constructor
  · exact Nat.le_trans (list_nodes _ _ (fun t m => (a t m).1))
      (Nat.le_trans (Nat.succ_le_succ (Nat.mul_le_mul_right _ l)) (Nat.le_add_right ..))
  exact BitsOk.up (allOk _ _ (fun t m => (a t m).2)) (Nat.le_add_left ..)
end AckermannBVASS.Joint.Effective.Geometric
