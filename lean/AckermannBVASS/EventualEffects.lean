import AckermannBVASS.IntegerEffects

namespace AckermannBVASS

/-- A fixed tour whose visits can realize every eventually growing
    nonnegative coefficient family. The tour's own effect is the offset. -/
def TourEffectTail (E : Q → Q → Effect d → Prop) (o : Q)
    (H : Fin k → Effect d) (offset : Effect d) : Prop :=
  ∀ (u v : Fin k → Int), (∀ i, 0 ≤ u i) → (∀ i, 0 < v i) →
    ∃ N : Nat, ∀ n ≥ N, ∃ body, EffectWalk E o o body ∧
      wordEffect body = addEffect offset (weightedEffect H (fun i => u i+(n : Int)*v i))

private theorem finite_abs_bound (f : Fin k → Int) :
    ∃ B : Nat, ∀ i, (f i).natAbs ≤ B := by
  induction k with
  | zero => exact ⟨0,fun i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨B,hB⟩ := ih (fun i => f i.succ)
    exact ⟨max (f 0).natAbs B,fun i => Fin.cases (Nat.le_max_left ..)
      (fun j => Nat.le_trans (hB j) (Nat.le_max_right ..)) i⟩

private theorem nonnegative_shift (b v : Fin k → Int) (positive : ∀ i, 0 < v i) :
    ∃ T : Nat, ∀ i, 0 ≤ b i + (T : Int)*v i := by
  obtain ⟨B,hB⟩ := finite_abs_bound b
  refine ⟨B,fun i => ?_⟩
  have abs := Int.le_natAbs (a := -(b i))
  rw [Int.natAbs_neg] at abs
  have lo := Int.mul_le_mul_of_nonneg_left (show (1 : Int) ≤ v i by have := positive i; omega)
    (Int.natCast_nonneg B)
  have hi := hB i
  rw [Int.mul_one] at lo
  omega

theorem tour_residue_tail {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {offset w delta : Effect d}
    (tour : TourEffectTail E o H offset)
    (isOffset : IntegerEffectSpan H offset) (isDirection : IntegerEffectSpan H w)
    (isDelta : IntegerEffectSpan H delta)
    (step : Nat) (v : Fin k → Int)
    (positive : ∀ i, 0 < v i) (scale : weightedEffect H v = scaleEffect step w)
    (r : Nat) :
    ∃ T : Nat, ∀ t ≥ T, ∃ body, EffectWalk E o o body ∧
      wordEffect body = addEffect delta (scaleEffect (r+t*step) w) := by
  have coeffs := (isDelta.add (isDirection.scale r)).add isOffset.neg
  obtain ⟨u,ueq⟩ := coeffs
  obtain ⟨m,shift⟩ := nonnegative_shift u v positive
  obtain ⟨N,hN⟩ := tour (fun i => u i+(m : Int)*v i) v shift positive
  refine ⟨m+N,fun t ht => ?_⟩
  have tailTime : N ≤ t-m := by omega
  obtain ⟨body,walk,eq⟩ := hN (t-m) tailTime
  refine ⟨body,walk,eq.trans ?_⟩
  have cEq : (fun i => (u i+(m : Int)*v i)+((t-m : Nat) : Int)*v i) =
      (fun i => u i+(t : Int)*v i) := by
    funext i
    have cancel : (m : Int)+((t-m : Nat) : Int) = (t : Int) := by omega
    rw [Int.add_assoc,← Int.add_mul,cancel]
  rw [cEq,weightedEffect_add,weightedEffect_scale,ueq,scale]
  funext j
  simp only [addEffect,negEffect,scaleEffect,Int.natCast_add,Int.natCast_mul,Int.add_mul,Int.mul_assoc]
  omega

/-- Proof of the residue-class step of Lemma 4.1. The strictly positive
    coefficients of a multiple of the direction absorb every signed residue. -/
theorem tailEffect_of_tour {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {offset w : Effect d}
    (tour : TourEffectTail E o H offset) (isOffset : IntegerEffectSpan H offset)
    (isDirection : IntegerEffectSpan H w) (a : Nat) (aPos : 0 < a)
    (v : Fin k → Int) (positive : ∀ i, 0 < v i)
    (scale : weightedEffect H v = scaleEffect a w) : TailEffect E o H w := by
  classical
  intro delta isDelta
  have residue (r : Fin a) :=
    tour_residue_tail tour isOffset isDirection (IntegerEffectSpan.of_signed isDelta)
      a v positive scale r.val
  let thresholds : Fin a → Nat := fun r => Classical.choose (residue r)
  let M := (List.ofFn thresholds).sum
  have leM (i : Fin a) : thresholds i ≤ M := by
    have ofMem (xs : List Nat) {n : Nat} (h : n ∈ xs) : n ≤ xs.sum := by
      induction xs with
      | nil => cases h
      | cons p ps ih =>
        simp only [List.sum_cons]
        rcases List.mem_cons.mp h with rfl | h
        · omega
        · have := ih h
          omega
    exact ofMem _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨M*a,fun n hn => ?_⟩
  let r : Fin a := ⟨n%a,Nat.mod_lt _ aPos⟩
  have qLarge : thresholds r ≤ n/a :=
    Nat.le_trans (leM r) ((Nat.le_div_iff_mul_le aPos).mpr hn)
  obtain ⟨body,walk,eq⟩ := Classical.choose_spec (residue r) (n/a) qLarge
  have divEq : r.val+(n/a)*a = n := by
    change n%a+(n/a)*a = n
    rw [Nat.add_comm,Nat.mul_comm (n/a)]
    exact Nat.div_add_mod n a
  rw [divEq] at eq
  exact ⟨body,walk,eq⟩

theorem bounded_tail_of_positive_tour {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {offset w : Effect d}
    (tour : TourEffectTail E o H offset) (isOffset : IntegerEffectSpan H offset)
    (isDirection : IntegerEffectSpan H w) (a : Nat) (aPos : 0 < a)
    (v : Fin k → Int) (positive : ∀ i, 0 < v i)
    (scale : weightedEffect H v = scaleEffect a w) :
    ∃ bank : CycleBank E o H w, ∀ delta, InEffectLattice H delta →
      ∃ N : Nat, ∀ n ≥ N, ∀ x y : Vec d,
        (∀ j, bank.buffer ≤ x j) → (∀ j, bank.buffer ≤ y j) →
        intVec y = addEffect (intVec x) (addEffect delta (scaleEffect n w)) →
        Executes E o o x y := by
  obtain ⟨b⟩ := CycleBank.exists_of_tail (tailEffect_of_tour tour isOffset isDirection a aPos v positive scale)
  exact ⟨b, b.execute_tail isDirection.to_signed⟩

end AckermannBVASS
