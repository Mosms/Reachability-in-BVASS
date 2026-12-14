import RayData
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

variable {solve : Unary.Solver D d} {C : Dimension.Core T r H}
  {L₀ : LinearChart d}

structure SmallRay (s : Nat) (R : Ray C solve p) : Prop where
  base : norm R.base ≤ s
  step : norm R.step ≤ s
  run : Height.small (system T) s p R.base

def PartBound (s : Nat) (z : Part C solve p) : Prop :=
  match z with
  | .inl f => WallSize s f
  | .inr R => SmallRay s R

def StartBound (s a : Nat) (C : Dimension.Core T r H) (solve : Unary.Solver D d) (p : Fin q) :=
  ∀ {x w : Vec d}, norm w ≤ s*s → Strict H (intVec w) → Dimension.Good C solve p x →
    ∀ ex : ∃ n, Reach (system T) p (add x (nsmul n w)),
    let j := (Dimension.start solve ex).val
    j ≤ a*(norm x+1) ∧ Height.small (system T) (a*(norm x+1)) p (add x (nsmul j w))

def partSize (s a t : Nat) := s+s*s+s*(s*t)+t+a*t*(s*s)+a*t

theorem period_size {P : List (Vec d)} (l : P.length ≤ s)
    (small : ∀ y ∈ P, norm y ≤ s) : norm (periodSum P) ≤ s*s := by
  apply norm_upper; intro j
  unfold periodSum monoidSum
  apply total_fin l
  intro i; simp only [Nat.one_mul]
  exact Nat.le_trans (norm_covers _ _) (small _ (List.get_mem _ i))

theorem choice_bound (dim : d ≤ s) (dual : DualSize s H)
    (start : StartBound s u C solve p) (ok : Dimension.Fits C solve p L₀)
    (l : L₀.2.length ≤ s) (small : ∀ y ∈ L₀.2, norm y ≤ s) (size : norm L₀.1+1 ≤ t) :
    PartBound (C := C) (solve := solve) (p := p) (partSize s u t) (choosePart ok).1 ∧
      (choosePart ok).2.val ≤ u*(norm L₀.1+1)+2 := by
  have lim := Nat.mul_le_mul_left u size
  unfold choosePart
  dsimp only
  split
  · rename_i g e
    have mag := dual.row g (List.mem_filter.mp (List.mem_of_mem_head? e)).1
    have bound := Nat.le_trans (dot_size mag (t := t) (x := intVec L₀.1)
      (fun i => by simpa [intVec] using Nat.le_trans (norm_covers L₀.1 i) (show norm L₀.1 ≤ t by omega))) (Nat.mul_le_mul_right _ dim)
    refine ⟨⟨?_,?_⟩,Nat.zero_le _⟩
    · exact Nat.le_trans bound (by unfold partSize; omega)
    exact fun i => Nat.le_trans (mag i) (by unfold partSize; omega)
  have ps := period_size l small
  have use (h : Strict H (intVec (periodSum L₀.2))) := start ps h (ok _ (basePoint L₀))
    (eventual C solve (ok _ (basePoint L₀)) h)
  dsimp only
  rename_i e
  have strict := strictStep ok (by
    intro g mem
    apply Int.lt_of_not_ge; intro le
    have h : g ∈ (DualBasis.rows H).filter (fun g => decide (dot g.val (intVec (periodSum L₀.2)) ≤ 0)) :=
      List.mem_filter.mpr ⟨mem,decide_eq_true le⟩
    rw [List.head?_eq_none_iff.mp e] at h; contradiction)
  obtain ⟨idx,run⟩ := use strict
  refine ⟨⟨?_,Nat.le_trans ps (by unfold partSize; omega),small_up run
    (Nat.le_trans lim (by unfold partSize; omega))⟩,Nat.add_le_add_right idx _⟩
  apply norm_upper
  intro j
  exact Nat.le_trans (Nat.add_le_add (norm_covers L₀.1 j)
    (Nat.mul_le_mul (Nat.le_trans idx lim) (Nat.le_trans (norm_covers _ j) ps)))
    (by unfold partSize; omega)
end AckermannBVASS.Joint.Effective.Geometric
