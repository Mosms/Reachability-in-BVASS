import QEDNF
import Charts
import BoxSize
namespace AckermannBVASS.QE
open Small Slack Invariant

theorem ofFn_sum (f : Fin n → Nat) (h : ∀ i, f i ≤ B) : (List.ofFn f).sum ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih _ (fun i => h i.succ)) (h 0)

theorem fresh (f : Fin n → Fin m) (inj : ∀ i j, f i = f j → i = j)
    (a : Effect n) (j : Fin m) :
    renameRow n a f j = 0 ∨ ∃ i, j = f i ∧ renameRow n a f j = a i := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let b := fun i : Fin n => a i.succ
    have hg : ∀ i l, g i = g l → i = l := fun i l e => Fin.succ_inj.mp (inj _ _ e)
    have eq : renameRow (n+1) a f j =
        (if j = f 0 then a 0 else 0) + renameRow n b g j := rfl
    rw [eq]
    rcases ih g hg b with e|⟨i,h,e⟩
    · rw [e,Int.add_zero]
      split
      · rename_i z; exact .inr ⟨0,z,rfl⟩
      exact .inl rfl
    · have ne : j ≠ f 0 := fun z => Fin.succ_ne_zero i (inj i.succ 0 (h.symm.trans z))
      exact .inr ⟨i.succ,h,by rw [ite_eq_right ne,Int.zero_add,e]⟩

theorem slack_bounds {C : Conjunction n} (h : ∀ a ∈ C, Fits B (B+B+1) a) (i : Fin C.length) :
    (Slack.row C i).constant.natAbs ≤ B+B+1 ∧
    ∀ j, ((Slack.row C i).coefficients j).natAbs ≤ B+B+B+1 := by
  let a := C.get i
  have t := h a (List.get_mem C i)
  have hr (j : Fin (n+(C.length+C.length))) :
      (renameRow n a.term.coefficients (Fin.castAdd _) j).natAbs ≤ B := by
    rcases fresh (Fin.castAdd (C.length+C.length)) (by intro u v e; have h := congrArg Fin.val e; exact Fin.ext h)
      a.term.coefficients j with e|⟨l,_,e⟩
    · rw [e]; exact Nat.zero_le _
    rw [e]; exact t.2.1 l
  have m := t.1
  have u := t.2.2
  unfold Slack.row
  change (constraint a.kind _ _ _).constant.natAbs ≤ _ ∧ _
  cases e : a.kind with
  | weak | equal =>
    constructor
    · simpa [a,constraint,AffineTerm.add,coord] using u
    intro j
    have z := hr j
    simp only [← show a = C.get i from rfl,e,constraint,AffineTerm.add,coord,coordinateRow]
    first | (split <;> omega) | omega
  | congruence k =>
    have l : k ≤ B := by cases k <;> simp_all [modulus]
    constructor
    · simpa [a,constraint,AffineTerm.add,AffineTerm.scale,coord] using u
    intro j
    have z := hr j
    simp only [← show a = C.get i from rfl,e,constraint,AffineTerm.add,AffineTerm.scale,coord,coordinateRow]
    split <;> split <;> simp <;> omega

def rowLimit (s : Nat) := 2*((s+s+1)+(s+(s+s))*(s+s+s+1))+1
def rangeLimit (s : Nat) := rowLimit s ^ (2^s-1)

theorem range_bound {C : Conjunction n} (le : n ≤ s) (len : C.length ≤ s)
    (h : ∀ a ∈ C, Fits s (s+s+1) a) : radius (equations C) ≤ rangeLimit s := by
  have l : (equations C).length ≤ s := by simpa [equations] using len
  apply Nat.le_trans _ (Nat.pow_le_pow_right (show 0 < rowLimit s by unfold rowLimit; omega)
    (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide : 0 < 2) l) 1))
  apply row_power
  intro a m
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨u,g⟩ := slack_bounds h i
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.add_le_add u (Nat.le_trans
    (ofFn_sum _ g) (Nat.mul_le_mul_right _ (by omega)))))
end AckermannBVASS.QE
