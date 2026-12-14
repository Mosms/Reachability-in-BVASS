import AckermannBVASS.PresburgerElimination
import AckermannBVASS.TreeProjection
import AckermannBVASS.Dickson

namespace AckermannBVASS

def emptyVector : Vec 0 := Fin.elim0

def QuantifierFree.finiteBound (p : QuantifierFree 1) : Nat :=
  (intMaximum (p.unitForm.cuts.map (fun b => b.value emptyVector))).toNat

theorem QuantifierFree.finiteBound_correct (p : QuantifierFree 1)
    (bounded : ∃ B, ∀ n, p.holds (Fin.cases n emptyVector) → n ≤ B) {n : Nat}
    (h : p.holds (Fin.cases n emptyVector)) : n ≤ p.finiteBound := by
  obtain ⟨B,upper⟩ := bounded
  by_cases within : n ≤ p.finiteBound
  · exact within
  · exfalso
    let P := p.unitForm.period
    let A := p.scaleHead
    let m := n+(B+1)*P
    have pPos : 1 ≤ P := p.unitForm.period_pos
    have aPos : 1 ≤ A := p.scaleHead_pos
    have count := Nat.mul_le_mul_left (B+1) pPos
    rw [Nat.mul_one] at count
    have large : B < m := by change B < n+(B+1)*P; omega
    apply Nat.not_lt_of_ge (upper m ?_) large
    apply (p.unitForm_at emptyVector m).mp
    have holds := (p.unitForm_at emptyVector n).mpr h
    have nx : n ≤ A*n := by simpa using Nat.mul_le_mul_right n aPos
    have pos : n ≤ m := Nat.le_add_right ..
    have order := Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr pos) (Int.natCast_nonneg A)
    have repeated : (p.unitForm.period : Int) ∣ (A : Int)*(m : Int)-(A : Int)*(n : Int) := by
      refine ⟨(A : Int)*(B+1 : Nat),?_⟩
      change (A : Int)*(m : Int)-(A : Int)*(n : Int) = ↑P*((A : Int)*↑(B+1))
      have castM : (m : Int) = (n : Int)+(↑(B+1) : Int)*↑P := by
        simp only [m,Int.natCast_add,Int.natCast_mul]
      rw [castM,Int.mul_add,show (A : Int)*↑n + (A : Int)*(↑(B+1)*↑P) - (A : Int)*↑n =
        (A : Int)*(↑(B+1)*↑P) by omega]
      ac_rfl
    have no (b : AffineTerm 0) (hb : b ∈ p.unitForm.cuts) :
        ¬ ((A : Int)*(n : Int) < b.value emptyVector ∧ b.value emptyVector ≤ (A : Int)*(m : Int)) := by
      have le : b.value emptyVector ≤ intMaximum (p.unitForm.cuts.map (fun c => c.value emptyVector)) :=
        le_intMaximum _ (List.mem_map.mpr ⟨b,hb,rfl⟩)
      have nonneg := intMaximum_nonneg (p.unitForm.cuts.map (fun b => b.value emptyVector))
      have repr : (p.finiteBound : Int) = intMaximum (p.unitForm.cuts.map (fun b => b.value emptyVector)) :=
        Int.toNat_of_nonneg nonneg
      have nx' : (n : Int) ≤ (A : Int)*(n : Int) := by exact_mod_cast nx
      omega
    exact (p.unitForm.preserves emptyVector order repeated no).mpr holds

def prependValues (n : Nat) : {m : Nat} → Vec m → Vec n → Vec (n+m)
  | 0,_,base => base
  | m+1,head,base => Fin.cases (head 0) (prependValues n (fun j : Fin m => head j.succ) base)

def leftVars (n : Nat) (j : Fin m) : Fin (n+m) := ⟨j.val,by have := j.isLt; omega⟩

def rightVars (m : Nat) (j : Fin n) : Fin (n+m) := ⟨m+j.val,by have := j.isLt; omega⟩

theorem prependValues_left (n : Nat) (a : Vec m) (b : Vec n) (j : Fin m) :
    prependValues n a b (leftVars n j) = a j := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · have eq : leftVars n j.succ = (leftVars n j).succ := rfl
      simp only [eq,prependValues,Fin.cases_succ]
      exact ih (fun i => a i.succ) j

theorem prependValues_right (a : Vec m) (b : Vec n) (j : Fin n) :
    prependValues n a b (rightVars m j) = b j := by
  induction m with
  | zero =>
    have eq : rightVars 0 j = j := Fin.ext (Nat.zero_add _)
    rw [eq]
    rfl
  | succ m ih =>
    have eq : rightVars (m+1) j = (rightVars m j).succ := Fin.ext (by
      change m+1+j.val = m+j.val+1
      omega)
    simp only [eq,prependValues,Fin.cases_succ]
    exact ih (fun i => a i.succ)

def Presburger.bind (n : Nat) : (m : Nat) → Presburger (n+m) → Presburger n
  | 0,p => p
  | m+1,p => Presburger.bind n m (.existsNat p)

theorem Presburger.bind_correct (m : Nat) (p : Presburger (n+m)) (base : Vec n) :
    (Presburger.bind n m p).holds base ↔ ∃ a : Vec m, p.holds (prependValues n a base) := by
  induction m with
  | zero =>
    exact ⟨fun h => ⟨emptyVector,h⟩,fun ⟨_,h⟩ => h⟩
  | succ m ih =>
    rw [Presburger.bind,ih]
    constructor
    · rintro ⟨a,k,h⟩
      refine ⟨Fin.cases k a,?_⟩
      have eq : prependValues n (Fin.cases k a) base = Fin.cases k (prependValues n a base) := by
        funext j
        simp only [prependValues,Fin.cases_succ,Fin.cases_zero]
      exact eq.symm ▸ h
    · rintro ⟨a,h⟩
      exact ⟨fun j => a j.succ,a 0,h⟩

def Presburger.projectCoordinate (p : Presburger n) (j : Fin n) : Presburger 1 :=
  let row := (AffineTerm.scale (-1) ⟨coordinateRow (leftVars 1 j),0⟩).add
    ⟨coordinateRow (rightVars n (0 : Fin 1)),0⟩
  Presburger.bind 1 n (.and (p.rename (leftVars 1)) (.equal row.coefficients row.constant))

theorem Presburger.projectCoordinate_correct (p : Presburger n) (j : Fin n) (u : Vec 1) :
    (p.projectCoordinate j).holds u ↔ ∃ x, p.holds x ∧ x j = u 0 := by
  let row := (AffineTerm.scale (-1) ⟨coordinateRow (leftVars 1 j),0⟩).add
    ⟨coordinateRow (rightVars n (0 : Fin 1)),0⟩
  change (Presburger.bind 1 n (.and (p.rename (leftVars 1)) (.equal row.coefficients row.constant))).holds u ↔ _
  rw [bind_correct]
  apply exists_congr
  intro x
  change (p.rename (leftVars 1)).holds (prependValues 1 x u) ∧ row.value (prependValues 1 x u) = 0 ↔ _
  have rowValue : row.value (prependValues 1 x u) = -(x j : Int)+(u 0 : Int) := by
    dsimp only [row]
    rw [AffineTerm.value_add,AffineTerm.value_scale]
    change (-1 : Int)*affine (coordinateRow (leftVars 1 j)) 0 (prependValues 1 x u) +
      affine (coordinateRow (rightVars n (0 : Fin 1))) 0 (prependValues 1 x u) = _
    simp [affine_coordinateRow,prependValues_left,prependValues_right]
  rw [rename_correct,rowValue]
  simp only [prependValues_left]
  exact and_congr Iff.rfl (by omega)

def Presburger.coordinateBound (p : Presburger n) (j : Fin n) : Nat :=
  (p.projectCoordinate j).eliminateQuantifiers.finiteBound

theorem Presburger.coordinateBound_correct (p : Presburger n) (j : Fin n)
    (bounded : ∃ B, ∀ x, p.holds x → x j ≤ B) {x : Vec n} (h : p.holds x) :
    x j ≤ p.coordinateBound j := by
  let QF := (p.projectCoordinate j).eliminateQuantifiers
  have all : ∃ B, ∀ k, QF.holds (Fin.cases k emptyVector) → k ≤ B := by
    obtain ⟨B,upper⟩ := bounded
    refine ⟨B,fun k hk => ?_⟩
    obtain ⟨v,hm,eq⟩ := (p.projectCoordinate_correct j _).mp
      (((p.projectCoordinate j).eliminateQuantifiers_correct _).mp hk)
    simpa [eq] using upper v hm
  apply QF.finiteBound_correct all
  exact ((p.projectCoordinate j).eliminateQuantifiers_correct _).mpr
    ((p.projectCoordinate_correct j _).mpr ⟨x,h,rfl⟩)

end AckermannBVASS
