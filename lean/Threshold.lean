import PumpSearch

namespace AckermannBVASS.Pump
open Siblings Rows Tail Directions Residue

def code (sel : Fin n → Fin d) : Vec d := fun j => if seen sel j then 0 else 1

theorem code_mem (sel : Fin n → Fin d) : code sel ∈ boxVectors 1 d := by
  apply (boxVectors_correct ..).mpr
  intro j
  unfold code
  split <;> decide

theorem seen_code (sel : Fin n → Fin d) : seen (zerosOf (code sel)).get = seen sel := by
  funext j
  have h := seen_spec (zerosOf (code sel)).get j
  rw [← zeros_spec] at h
  cases e : seen sel j <;> simp [code,e] at h <;> exact h

variable {H : Fin m → Effect d} {T : Table D d q} (solve : Unary.Solver D d)
  (N : Network T H) (tour : Tour N) (pos : Positive H)

def cost (v : Vec d) (p : Fin q) : Nat :=
  let sel := (zerosOf v).get
  match e : choose sel H with
  | none => 0
  | some _ => wordMagnitude (obtainWord solve T sel (possible N tour pos (chosen sel H e) p)).val

def threshold : Nat :=
  ((boxVectors 1 d).map fun v => ((List.finRange q).map (cost solve N tour pos v)).sum).sum

theorem bound (v : Vec d) (h : v ∈ boxVectors 1 d) (p : Fin q) :
    cost solve N tour pos v p ≤ threshold solve N tour pos :=
  Nat.le_trans (summand (List.mem_map.mpr ⟨p,List.mem_finRange p,rfl⟩) :
    cost solve N tour pos v p ≤ ((List.finRange q).map (cost solve N tour pos v)).sum)
    (summand (List.mem_map.mpr ⟨v,h,rfl⟩))

theorem uniform_negative {sel : Fin n → Fin d} (ok : Valid sel H u) (p : Fin q) :
    Negative sel T (fun _ => threshold solve N tour pos) p := by
  let s := (zerosOf (code sel)).get
  have valid : Valid s H u := by
    unfold Valid s
    rw [seen_code]
    exact ok
  have lim := bound solve N tour pos _ (code_mem sel) p

  cases e : choose s H with
  | none => exact (missing s H e ⟨u,valid⟩).elim
  | some v =>
    let w := obtainWord solve T s (possible N tour pos (chosen s H e) p)
    have le : wordMagnitude w.val ≤ threshold solve N tour pos := by
      apply Nat.le_trans _ lim
      unfold cost
      dsimp only
      split
      · rename_i bad
        exact False.elim (by rw [show choose (zerosOf (code sel)).get H = some v from e] at bad; contradiction)
      · rename_i other
        have same := Option.some.inj (e.symm.trans other)
        subst v
        exact Nat.le_refl _
    refine ⟨w.val,w.property.1,?_,fun _ => le⟩
    intro j
    have mem : seen s (sel j) = true := by
      unfold s
      rw [seen_code]
      exact (seen_spec ..).mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := (seen_spec ..).mp mem
    rw [sum_mask,← hi]
    exact w.property.2 i

end AckermannBVASS.Pump
