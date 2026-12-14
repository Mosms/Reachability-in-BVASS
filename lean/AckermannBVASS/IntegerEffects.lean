import AckermannBVASS.TailCycles

namespace AckermannBVASS

def weightedEffect (H : Fin k → Effect d) (z : Fin k → Int) : Effect d :=
  fun j => (List.ofFn (fun i => z i * H i j)).sum

private theorem weighted_succ (H : Fin (k+1) → Effect d) (z : Fin (k+1) → Int) (j : Fin d) :
    weightedEffect H z j = z 0 * H 0 j +
      weightedEffect (fun i => H i.succ) (fun i => z i.succ) j := by
  simp [weightedEffect,List.ofFn_succ]

theorem weightedEffect_add (H : Fin k → Effect d) (u v : Fin k → Int) :
    weightedEffect H (fun i => u i+v i) = addEffect (weightedEffect H u) (weightedEffect H v) := by
  funext j
  induction k with
  | zero => simp [weightedEffect,addEffect]
  | succ k ih =>
    simp only [weighted_succ,addEffect,Int.add_mul]
    have e := ih (fun i => H i.succ) (fun i => u i.succ) (fun i => v i.succ)
    simp only [addEffect] at e
    omega

theorem weightedEffect_scale (H : Fin k → Effect d) (u : Fin k → Int) (q : Int) :
    weightedEffect H (fun i => q * u i) = fun j => q * weightedEffect H u j := by
  funext j
  induction k with
  | zero => simp [weightedEffect]
  | succ k ih =>
    simp only [weighted_succ,Int.mul_add,Int.mul_assoc]
    have e := ih (fun i => H i.succ) (fun i => u i.succ)
    rw [e]

theorem weightedEffect_zero (H : Fin k → Effect d) :
    weightedEffect H (fun _ => 0) = (fun _ => 0) := by
  funext j
  induction k with
  | zero => simp [weightedEffect]
  | succ k ih =>
    rw [weighted_succ]
    simp [ih]

def unitCoeff (idx : Fin k) (amount : Int) : Fin k → Int := fun j => if j = idx then amount else 0

theorem weightedEffect_unit (H : Fin k → Effect d) (idx : Fin k) (a : Int) :
    weightedEffect H (unitCoeff idx a) = fun j => a * H idx j := by
  funext j
  induction k with
  | zero => exact Fin.elim0 idx
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) idx
    · rw [weighted_succ]
      have e : (fun i : Fin k => unitCoeff (0 : Fin (k+1)) a i.succ) = (fun _ => 0) := by
        funext i
        simp [unitCoeff,Fin.succ_ne_zero]
      rw [e,weightedEffect_zero]
      simp [unitCoeff]
    · rw [weighted_succ]
      have nz : (0 : Fin (k+1)) ≠ i.succ := Ne.symm (Fin.succ_ne_zero _)
      simpa [unitCoeff,nz] using (show
        weightedEffect (fun j => H j.succ) (fun j => if j = i then a else 0) j =
          a * H i.succ j from ih (fun j => H j.succ) i)

def IntegerEffectSpan (H : Fin k → Effect d) (w : Effect d) : Prop :=
  ∃ v : Fin k → Int, weightedEffect H v = w

theorem IntegerEffectSpan.add {H : Fin k → Effect d} {x y : Effect d}
    (a : IntegerEffectSpan H x) (b : IntegerEffectSpan H y) :
    IntegerEffectSpan H (addEffect x y) := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  exact ⟨fun j => u j+v j, by rw [weightedEffect_add,hu,hv]⟩

theorem IntegerEffectSpan.scale {H : Fin k → Effect d} {x : Effect d}
    (a : IntegerEffectSpan H x) (n : Nat) : IntegerEffectSpan H (scaleEffect n x) := by
  obtain ⟨u,hu⟩ := a
  exact ⟨fun j => (n : Int)*u j, by rw [weightedEffect_scale,hu]; rfl⟩

theorem IntegerEffectSpan.neg {H : Fin k → Effect d} {x : Effect d}
    (a : IntegerEffectSpan H x) : IntegerEffectSpan H (negEffect x) := by
  obtain ⟨u,hu⟩ := a
  refine ⟨fun j => (-1)*u j,?_⟩
  rw [weightedEffect_scale,hu]
  funext j
  simp [negEffect]

theorem IntegerEffectSpan.of_signed {H : Fin k → Effect d} {w : Effect d}
    (h : InEffectLattice H w) : IntegerEffectSpan H w := by
  obtain ⟨s,rfl⟩ := h
  have one (idx : Fin (k+k+1)) : IntegerEffectSpan H (offsetKind H idx) := by
    refine Fin.cases ?_ (fun i => ?_) idx
    · exact ⟨fun _ => 0,weightedEffect_zero _⟩
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · refine ⟨unitCoeff j 1,?_⟩
        rw [weightedEffect_unit]
        funext l
        simp [offsetKind]
      · refine ⟨unitCoeff j (-1),?_⟩
        rw [weightedEffect_unit]
        funext l
        simp only [offsetKind,Fin.cases_succ,Fin.addCases_right,negEffect,Int.neg_mul,Int.one_mul]
  induction s with
  | nil => exact ⟨fun _ => 0,weightedEffect_zero _⟩
  | cons i s ih =>
    rw [List.map_cons,wordEffect_cons]
    exact (one i).add ih

private theorem signed_offset_one (H : Fin k → Effect d) (i : Fin k) :
    InEffectLattice H (H i) := by
  refine ⟨[(i.castAdd k).succ],?_⟩
  funext j
  simp [offsetKind,wordEffect]

private theorem signed_offset_minus (H : Fin k → Effect d) (i : Fin k) :
    InEffectLattice H (negEffect (H i)) := by
  refine ⟨[(i.natAdd k).succ],?_⟩
  funext j
  simp only [offsetKind,wordEffect,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Fin.cases_succ,Fin.addCases_right]

private theorem signed_offset_int (H : Fin k → Effect d) (i : Fin k) (a : Int) :
    InEffectLattice H (fun j => a*H i j) := by
  cases a with
  | ofNat n => exact (signed_offset_one H i).scale n
  | negSucc n =>
    have h := (signed_offset_minus H i).scale (n+1)
    have eq : scaleEffect (n+1) (negEffect (H i)) = (fun j => Int.negSucc n * H i j) := by
      funext j
      simp only [scaleEffect,negEffect,Int.mul_neg,Int.neg_mul,Int.negSucc_eq,Int.natCast_succ]
    exact eq ▸ h

theorem IntegerEffectSpan.to_signed {H : Fin k → Effect d} {w : Effect d}
    (h : IntegerEffectSpan H w) : InEffectLattice H w := by
  obtain ⟨v,rfl⟩ := h
  have finite (ks : List (Fin k)) : InEffectLattice H (wordEffect (ks.map fun i j => v i*H i j)) := by
    induction ks with
    | nil => exact ⟨[],rfl⟩
    | cons i ks ih =>
      rw [List.map_cons,wordEffect_cons]
      exact (signed_offset_int H i (v i)).add ih
  have eq : wordEffect ((List.finRange k).map (fun i j => v i * H i j)) = weightedEffect H v := by
    funext j
    simp [List.finRange,wordEffect,weightedEffect,Function.comp_def]
  exact eq ▸ finite (List.finRange k)

end AckermannBVASS
