import LinearSpan
namespace AckermannBVASS.Small
variable {H : Fin m → Effect d} {w : Effect d}

theorem replicate_effect (a : α) (f : α → Effect d) (n : Nat) :
    wordEffect ((List.replicate n a).map f) = scaleEffect n (f a) := by
  induction n with
  | zero => funext j; simp [wordEffect,scaleEffect]
  | succ n ih =>
    rw [List.replicate_succ,List.map_cons,wordEffect_cons,ih]
    funext j; simp [addEffect,scaleEffect,Int.add_mul,Int.add_comm]

def code (i : Fin m) (a : Int) : Fin (m+m+1) :=
  if a < 0 then (i.natAdd m).succ else (i.castAdd m).succ

theorem code_spec (i : Fin m) (a : Int) :
    scaleEffect a.natAbs (offsetKind H (code i a)) = (fun j => a*H i j) := by
  funext j
  cases a with
  | ofNat n =>
    rw [show code i (.ofNat n) = (i.castAdd m).succ by unfold code; exact ite_eq_right (show ¬ Int.ofNat n < 0 from Int.not_lt.mpr (Int.natCast_nonneg n))]
    simp [scaleEffect,offsetKind]
  | negSucc n =>
    rw [show code i (.negSucc n) = (i.natAdd m).succ by simp [code]]
    rw [show (Int.negSucc n).natAbs = n+1 from rfl]
    simp only [scaleEffect,offsetKind,Fin.cases_succ,Fin.addCases_right,negEffect,Int.mul_neg,
      Int.negSucc_eq,Int.neg_mul,Int.natCast_succ]

def copies (z : Effect m) (i : Fin m) := List.replicate (z i).natAbs (code i (z i))

theorem codes_spec (z : Effect m) (L : List (Fin m)) :
    wordEffect ((L.flatMap (copies z)).map (offsetKind H)) =
      wordEffect (L.map fun i j => z i*H i j) := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    rw [List.flatMap_cons,List.map_append,wordEffect_append,ih,List.map_cons,wordEffect_cons,
      copies,replicate_effect,code_spec]

def price (H : Fin m → Effect d) := m * factor H

theorem short_codes (h : InEffectLattice H w) :
    ∃ c : List (Fin (m+m+1)), wordEffect (c.map (offsetKind H)) = w ∧ c.length ≤ price H * edgeMagnitude w := by
  obtain ⟨z,e,g⟩ := short_coeff (IntegerEffectSpan.of_signed h)
  refine ⟨(List.finRange m).flatMap (copies z),?_,?_⟩
  · rw [codes_spec,← e]
    funext j; simp [wordEffect,List.finRange,weightedEffect,Function.comp_def]
  · have a := Joint.PlaneRank.flat_bound (List.finRange m) (copies z)
      (n := factor H * edgeMagnitude w) (fun i => by simpa [copies] using g i)
    simpa [price,Nat.mul_assoc] using a
end AckermannBVASS.Small
