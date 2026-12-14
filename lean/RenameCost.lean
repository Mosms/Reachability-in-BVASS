import Coefficients
import EffectiveGate
namespace AckermannBVASS.Scheme

def Injective (f : α → β) := ∀ i j, f i = f j → i = j

theorem nodes_rename {n k : Nat} (P : Presburger n) (f : Fin n → Fin k) :
    nodes (P.rename f) = nodes P := by
  induction P generalizing k <;> simp_all [nodes,Presburger.rename]

theorem BitsOk.up {P : Presburger n} (h : BitsOk b P) (le : b ≤ c) : BitsOk c P := by
  induction P with
  | le | equal => exact SmallTerm.up h le
  | congruent => exact ⟨SmallTerm.up h.1 le,Nat.le_trans h.2 le⟩
  | and _ _ ih jh | or _ _ ih jh => exact ⟨ih h.1,jh h.2⟩
  | not _ ih | existsNat _ ih => exact ih h

theorem rename_row {a : Effect n} (h : ∀ i, (a i).natAbs ≤ B) {f : Fin n → Fin k} (g : Injective f) :
    ∀ j, (renameRow n a f j).natAbs ≤ B := by
  intro j
  rcases rename_bound f g a j with e|⟨i,_,e⟩
  · rw [e]; exact Nat.zero_le _
  rw [e]; exact h _

theorem BitsOk.rename {P : Presburger n} (h : BitsOk B P)
    {f : Fin n → Fin k} (g : Injective f) : BitsOk B (P.rename f) := by
  induction P generalizing k with
  | le | equal => exact ⟨h.1,rename_row h.2 g⟩
  | congruent => exact ⟨⟨h.1.1,rename_row h.1.2 g⟩,h.2⟩
  | and _ _ ih jh | or _ _ ih jh => exact ⟨ih h.1 g,jh h.2 g⟩
  | not _ ih => exact ih h g
  | existsNat _ ih =>
    rw [Presburger.rename,BitsOk]
    apply ih h
    intro i j e
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp at e ⊢
    all_goals first | exact g _ _ e | exact False.elim (Fin.succ_ne_zero _ e.symm) | exact False.elim (Fin.succ_ne_zero _ e)

def Sized (B : Nat) (P : Presburger n) := nodes P ≤ B ∧ BitsOk B P

theorem Sized.up {P : Presburger n} (h : Sized b P) (l : b ≤ c) : Sized c P :=
  ⟨Nat.le_trans h.1 l,h.2.up l⟩

theorem Sized.rename {P : Presburger n} (h : Sized b P) {f : Fin n → Fin k} (l : Injective f) :
    Sized b (P.rename f) := ⟨by rw [nodes_rename]; exact h.1,h.2.rename l⟩

theorem Sized.join {P Q : Presburger n} (h : Sized b P) (g : Sized c Q) :
    Sized (b+c+1) (P.and Q) :=
  ⟨Nat.succ_le_succ (Nat.add_le_add h.1 g.1),h.2.up (by omega),g.2.up (by omega)⟩

open Joint Invariant
theorem transition_size (V : OrdinaryVASS d) (p q : Fin V.states) :
    Sized (V.edges.length*(d*2+1+1+1)+2+UnaryPrune.W V+2) (transition V p q) := by
  unfold transition
  constructor
  · rw [nodes]
    have g := List.length_filter_le (fun e => e.source == p && e.target == q) V.edges
    refine Nat.le_trans (show _ ≤ (V.edges.filter (fun e => e.source == p && e.target == q)).length *
      (d*2+1+1+1)+1+1 from ?_) ?_
    · apply Nat.succ_le_succ
      apply list_nodes (k := d*2+1+1)
      intro e _
      rw [nodes]
      exact Nat.succ_le_succ (zeros_nodes _)
    have := Nat.mul_le_mul_right (d*2+1+1+1) g
    omega
  · rw [BitsOk]
    apply allOk
    intro e m
    have l : edgeMagnitude e.update ≤ (V.edges.map fun t => edgeMagnitude t.update).sum :=
      Siblings.summand (List.mem_map.mpr ⟨_,(List.mem_filter.mp m).1,rfl⟩)
    rw [BitsOk,zeros]
    apply allOk
    intro i _
    have a : SmallTerm (UnaryPrune.W V) (.const (d+d) (e.update i)) :=
      ⟨Nat.le_trans (edge_abs_le e.update i) (Nat.le_trans l (Nat.le_add_left ..)),fun _ => Nat.zero_le _⟩
    exact (((coord_term (i.castAdd d)).addTerms a).addTerms
      (coord_term (i.natAdd d)).neg).up (by omega)
end AckermannBVASS.Scheme
