import FormulaSize
namespace AckermannBVASS.Scheme
open Invariant

def SmallTerm (K : Nat) (a : AffineTerm n) :=
  a.constant.natAbs ≤ K ∧ ∀ j, (a.coefficients j).natAbs ≤ K

theorem rename_bound (f : Fin n → Fin m) (inj : ∀ i j, f i = f j → i = j)
    (a : Effect n) (j : Fin m) :
    renameRow n a f j = 0 ∨ ∃ i, j = f i ∧ renameRow n a f j = a i := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    let g := fun i : Fin n => f i.succ
    let v := fun i : Fin n => a i.succ
    have sub : ∀ i j, g i = g j → i = j :=
      fun i j h => Fin.succ_inj.mp (inj _ _ h)
    have e : renameRow (n+1) a f j =
        (if j = f 0 then a 0 else 0) + renameRow n v g j := rfl
    rw [e]
    by_cases h : j = f 0
    · rw [ite_eq_left h]
      right
      refine ⟨0,h,?_⟩
      rcases ih g sub v with z | ⟨i,k,_⟩
      · rw [z,Int.add_zero]
      have bad : (0 : Fin (n+1)) = i.succ := inj _ _ (h.symm.trans k)
      exact False.elim (Fin.succ_ne_zero i bad.symm)
    rw [ite_eq_right h,Int.zero_add]
    rcases ih g sub v with z|⟨i,k,u⟩
    · exact .inl z
    exact .inr ⟨i.succ,k,u⟩

theorem SmallTerm.pushOne {a : AffineTerm n} (h : SmallTerm K a) : SmallTerm K (push 1 a) := by
  refine ⟨h.1,fun j => ?_⟩
  change (renameRow n a.coefficients (rightVars 1) j).natAbs ≤ K
  rcases rename_bound (rightVars 1) (fun i j e => by
    have := congrArg Fin.val e; simp [rightVars] at this; omega) a.coefficients j with z | ⟨i,_,e⟩
  · rw [z]; exact Nat.zero_le _
  rw [e]; exact h.2 _

theorem SmallTerm.addTerms {a b : AffineTerm n} (h : SmallTerm K a) (g : SmallTerm B b) :
    SmallTerm (K+B) (a.add b) :=
  ⟨Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add h.1 g.1),
    fun j => Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (h.2 j) (g.2 j))⟩

theorem SmallTerm.neg {a : AffineTerm n} (h : SmallTerm K a) :
    SmallTerm K (a.scale (-1)) := by simpa [SmallTerm,AffineTerm.scale] using h

theorem scaled (j : Fin n) (k : Int) (g : k.natAbs ≤ K) : SmallTerm K ((coord j).scale k) := by
  simp only [SmallTerm,AffineTerm.scale,coord,coordinateRow]
  constructor
  · simp
  intro i
  split <;> simp [g]

theorem coord_term (j : Fin n) : SmallTerm 1 (coord j) := by
  simp only [SmallTerm,coord,coordinateRow]
  exact ⟨by decide,fun i => by split <;> decide⟩

def BitsOk (K : Nat) : {n : Nat} → Presburger n → Prop
  | _,.le a b | _,.equal a b => SmallTerm K ⟨a,b⟩
  | _,.congruent a b m => SmallTerm K ⟨a,b⟩ ∧ m ≤ K
  | _,.and a b | _,.or a b => BitsOk K a ∧ BitsOk K b
  | _,.not a => BitsOk K a
  | _,.existsNat a => BitsOk K a

theorem SmallTerm.up {a : AffineTerm n} (h : SmallTerm K a) (le : K ≤ B) :
    SmallTerm B a := ⟨Nat.le_trans h.1 le,fun j => Nat.le_trans (h.2 j) le⟩

theorem allOk (L : List α) (f : α → Presburger n) (h : ∀ x ∈ L, BitsOk K (f x)) :
    BitsOk K (.all (L.map f)) := by
  induction L with
  | nil => exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
  | cons a L ih => exact ⟨h _ List.mem_cons_self,ih (fun x m => h x (List.mem_cons_of_mem _ m))⟩
end AckermannBVASS.Scheme
