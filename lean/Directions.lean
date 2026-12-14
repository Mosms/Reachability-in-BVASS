import ActiveRuns

namespace AckermannBVASS.Directions
open Tail Residue Rows

variable (sel : Fin n → Fin d) (H : Fin m → Effect d)

def seen (j : Fin d) := (List.finRange n).any fun i => sel i == j

theorem seen_spec (j : Fin d) : seen sel j = true ↔ ∃ i, sel i = j := by
  simp [seen]

def constraint (j : Fin d) : Presburger m :=
  let row := fun i => H i j
  if seen sel j then .equal row 0 else .not (.le row 0)

def formula : Presburger m :=
  .and (Presburger.all ((List.finRange m).map fun i => .not (.le (coordinateRow i) 0)))
    (Presburger.all ((List.finRange d).map (constraint sel H)))

def Valid (u : Vec m) :=
  (∀ i, 0 < u i) ∧ ∀ j, if seen sel j then weightedEffect H (intVec u) j = 0
    else 0 < weightedEffect H (intVec u) j

theorem valid_spec (u : Vec m) : (formula sel H).holds u ↔ Valid sel H u := by
  have eval (j : Fin d) : affine (fun i => H i j) 0 u = weightedEffect H (intVec u) j := by
    simp [affine,weightedEffect,intVec,Int.mul_comm]
  simp only [formula,Presburger.holds,Presburger.all_correct,List.forall_mem_map,List.mem_finRange,
    forall_const,affine_coordinateRow,Valid]
  apply and_congr
  · apply forall_congr'
    intro i
    omega
  · apply forall_congr'
    intro j
    cases h : seen sel j <;> simp [constraint,h,Presburger.holds,eval]

def choose := (formula sel H).minimalPoints.head?

theorem chosen (h : choose sel H = some u) : Valid sel H u := by
  exact (valid_spec ..).mp (((formula sel H).minimalPoints_correct u).mp
    (List.mem_of_mem_head? (by exact h))).1

theorem missing (h : choose sel H = none) : ¬ ∃ u, Valid sel H u := by
  rintro ⟨u,hu⟩
  obtain ⟨z,hz,_⟩ := dominated_minimal ((valid_spec ..).mpr hu)
  have mem := ((formula sel H).minimalPoints_correct z).mpr hz
  rw [List.head?_eq_none_iff.mp h] at mem
  contradiction

def vector (u : Vec m) : Vec d := fun j => (weightedEffect H (intVec u) j).toNat

variable {sel H} {u : Vec m}

theorem cast (h : Valid sel H u) : weightedEffect H (intVec u) = intVec (vector H u) := by
  funext j
  have hi := h.2 j
  exact (Int.toNat_of_nonneg (by split at hi <;> omega)).symm

theorem direction (h : Valid sel H u) : Direction sel (vector H u) := by
  intro j
  rw [← seen_spec]
  have hi := h.2 j
  unfold vector
  cases e : seen sel j <;> simp [e] at hi ⊢ <;> omega

variable {T : Table D d q} (N : Network T H)
def Tour := ∃ c, TourEffectTail (edge T) N.origin H c

theorem tail (tour : Tour N) (ok : Valid sel H u) (p : Fin q) :
    TailEffect (edge T) p H (intVec (vector H u)) := by
  obtain ⟨c,visit⟩ := tour
  obtain ⟨v,walk⟩ := N.back p
  have t := visit.connect walk (N.out p)
  apply tailEffect_of_tour t (t.offset_in_span (N.cycles p)) ⟨_,cast ok⟩ 1 (by decide) (intVec u)
  · exact fun i => Int.ofNat_lt.mpr (ok.1 i)
  · rw [cast ok]
    funext j
    simp [scaleEffect]

end AckermannBVASS.Directions
