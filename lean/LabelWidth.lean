import PatternBudget
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LabelWord LinearBVASS Scheme Invariant Relations
variable {T : Table D d q} {L : Word D d q} {H : Fin m → Effect d}

theorem no_filter : Sized 1 (Presburger.all ([] : List (Presburger d))) :=
  ⟨Nat.le_refl _,Nat.zero_le _,fun _ => Nat.zero_le _⟩

def letterWidth (s : Nat) := s+(s+0+1)+1+mergeSize (s+0) (s*2+1)+1
def wordUnit (s : Nat) := letterWidth s+1+mergeSize (s+s*s) 1+1

theorem letter_size (ht : TableSize s T) {z} (m : z ∈ T) : Width (letterWidth s) (label z) := by
  have ds := ht.dim
  have amb := ht.ambient
  have g : Sized (s*2+1) (LabelWord.legal z) := by
    unfold LabelWord.legal
    split
    · constructor
      · apply Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
        rw [List.length_finRange]; omega
      apply allOk
      intro j _
      constructor
      · change (-z.1.update j).natAbs ≤ _
        rw [Int.natAbs_neg]; exact Nat.le_trans (ht.updates z m j) (by omega)
      intro i
      simp only [coordinateRow,Int.natAbs_neg]
      split <;> simp
    exact no_filter.up (by omega)
  apply Width.up ((ht.labels z m).join (trivial_size D 0) (g.rename
    (f := Fin.castAdd 0) (fun _ _ e => Fin.ext (congrArg (@Fin.val (d+0)) e))) _)
  unfold letterWidth mergeSize; width_mono

theorem word_length (L : Word D d q) : width L = L.length*d := by
  induction L with
  | nil => simp [width]
  | cons a l ih => rw [width,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

theorem labels_size (ht : TableSize s T) (sub : L ⊆ T) (l : L.length ≤ s) :
    Width (D+1+L.length*wordUnit s) (LabelWord.labels L) := by
  induction L with
  | nil => simpa [LabelWord.labels] using trivial_size D 0
  | cons z L ih =>
    have u : L.length ≤ s := Nat.le_trans (Nat.le_succ _) l
    have g := ih (List.subset_of_cons_subset sub) u
    have f := letter_size ht (sub List.mem_cons_self)
    rw [LabelWord.labels,List.length_cons,Nat.succ_mul]
    apply Width.up (f.join g no_filter id)
    have le : mergeSize (d+width L) 1 ≤ mergeSize (s+s*s) 1 := by
      rw [word_length]
      have := ht.dim
      unfold mergeSize; width_mono
    unfold wordUnit; omega

theorem term_sum (ht : TableSize s T) (sub : L ⊆ T) (j : Fin d) :
    SmallTerm (L.length*(1+s)) (sumTerm L j) := by
  induction L with
  | nil => exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | cons z L ih =>
    have t := ih (List.subset_of_cons_subset sub)
    have a : SmallTerm s (.const (d+width L) (z.1.update j)) :=
      ⟨ht.updates z (sub List.mem_cons_self) j,fun _ => Nat.zero_le _⟩
    rw [sumTerm,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply SmallTerm.addTerms ((coord_term _).addTerms a)
    exact ⟨t.1,rename_row t.2 (fun _ _ e => Fin.ext (Nat.add_left_cancel
      (congrArg (@Fin.val (d+width L)) e)))⟩
end AckermannBVASS.Joint.Effective.Geometric
