import AckermannBVASS.LinearLogic

namespace AckermannBVASS

theorem nat_prod_positive (xs : List Nat) (all : ∀ x ∈ xs, 0 < x) : 0 < xs.prod := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    exact Nat.mul_pos (all x (by simp)) (ih (fun y hy => all y (by simp [hy])))

theorem nat_dvd_prod {xs : List Nat} {a : Nat} (h : a ∈ xs) : a ∣ xs.prod := by
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp h
  rw [List.prod_append,List.prod_cons]
  exact Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_left ..)

inductive UnitSlope where
  | zero
  | plus
  | minus

def UnitSlope.apply : UnitSlope → Int → Int
  | .zero,_ => 0
  | .plus,y => y
  | .minus,y => -y

structure UnitAtom (n : Nat) where
  slope : UnitSlope
  offset : AffineTerm n
  kind : LinearKind

def UnitAtom.holds (a : UnitAtom n) (x : Vec n) (y : Int) : Prop :=
  a.kind.holds (a.slope.apply y+a.offset.value x)

abbrev UnitForm (n : Nat) := BooleanForm (UnitAtom n)

def UnitForm.holds (a : UnitForm n) (x : Vec n) (y : Int) : Prop :=
  BooleanForm.holds (fun u : UnitAtom n => u.holds x y) a

def LinearAtom.headFactor (a : LinearAtom (n+1)) : Nat := max 1 (a.term.coefficients 0).natAbs

def LinearAtom.unitize (A : Nat) (a : LinearAtom (n+1)) : UnitAtom n :=
  let k := A / a.headFactor
  let slope := if a.term.coefficients 0 = 0 then UnitSlope.zero
    else if a.term.coefficients 0 < 0 then UnitSlope.minus else UnitSlope.plus
  ⟨slope,a.term.tail.scale k,a.kind.scale k⟩

theorem LinearAtom.unitize_correct (A : Nat) (positive : 0 < A) (a : LinearAtom (n+1))
    (divides : a.headFactor ∣ A) (x : Vec n) (y : Nat) :
    (a.unitize A).holds x ((A : Int)*(y : Int)) ↔ a.holds (Fin.cases y x) := by
  let f := a.headFactor
  let k := A/f
  have prod : k*f = A := Nat.div_mul_cancel divides
  have kPos : 0 < k := by
    cases eq : k with
    | zero => simp [eq] at prod; omega
    | succ => omega
  have factor : (k : Int)*(f : Int) = (A : Int) := by exact_mod_cast prod
  let c := a.term.coefficients 0
  have slope : (if c = 0 then UnitSlope.zero else if c < 0 then UnitSlope.minus else UnitSlope.plus).apply
        ((A : Int)*(y : Int)) = (k : Int)*(c*(y : Int)) := by
    by_cases zero : c = 0
    · simp [zero,UnitSlope.apply]
    · have absPos : 1 ≤ c.natAbs := by omega
      have fEq : f = c.natAbs := Nat.max_eq_right absPos
      by_cases sign : c < 0
      · have absEq : (f : Int) = -c := by
          rw [fEq,← Int.natAbs_neg]
          exact Int.natAbs_of_nonneg (by omega)
        rw [absEq,Int.mul_neg] at factor
        simp only [zero,sign,ite_false,ite_true,UnitSlope.apply,← Int.mul_assoc]
        rw [← factor,Int.neg_mul]
        simp
      · have absEq : (f : Int) = c := by
          rw [fEq]
          exact Int.natAbs_of_nonneg (by omega)
        rw [absEq] at factor
        simp only [zero,sign,ite_false,UnitSlope.apply]
        rw [← Int.mul_assoc,factor]
  have expand : (a.unitize A).slope.apply ((A : Int)*(y : Int)) + (a.unitize A).offset.value x =
      (k : Int)*(a.term.value (Fin.cases y x)) := by
    change _ + (a.term.tail.scale k).value x = _
    rw [AffineTerm.value_scale,AffineTerm.value_head_tail,Int.mul_add]
    exact congrArg (· + (k : Int)*a.term.tail.value x) slope
  change (a.kind.scale k).holds _ ↔ a.kind.holds _
  rw [expand]
  exact LinearKind.scale_iff kPos _ _

def QuantifierFree.scaleHead (p : QuantifierFree (n+1)) : Nat :=
  (p.atoms.map LinearAtom.headFactor).prod

theorem QuantifierFree.scaleHead_pos (p : QuantifierFree (n+1)) : 0 < p.scaleHead := by
  apply nat_prod_positive
  intro n hn
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
  have h : 1 ≤ a.headFactor := Nat.le_max_left ..
  omega

def QuantifierFree.unitForm (p : QuantifierFree (n+1)) : UnitForm n :=
  .and (p.map (LinearAtom.unitize p.scaleHead)) (.atom ⟨.plus,AffineTerm.const n 0,.congruence p.scaleHead⟩)

theorem QuantifierFree.unitize_at (p : QuantifierFree (n+1)) (x : Vec n) (y : Nat) :
    (p.map (LinearAtom.unitize p.scaleHead)).holds
      (fun a : UnitAtom n => a.holds x ((p.scaleHead : Int)*(y : Int))) ↔ p.holds (Fin.cases y x) := by
  rw [BooleanForm.holds_map]
  exact BooleanForm.holds_congr p (fun a ha => a.unitize_correct _ p.scaleHead_pos
    (nat_dvd_prod (List.mem_map.mpr ⟨a,ha,rfl⟩)) x y)

theorem QuantifierFree.unitForm_at (p : QuantifierFree (n+1)) (x : Vec n) (y : Nat) :
    p.unitForm.holds x ((p.scaleHead : Int)*(y : Int)) ↔ p.holds (Fin.cases y x) := by
  unfold QuantifierFree.unitForm UnitForm.holds
  simp only [BooleanForm.holds,UnitAtom.holds,UnitSlope.apply,LinearKind.holds,
    AffineTerm.value_const,Int.add_zero,Int.dvd_mul_right, and_true]
  exact p.unitize_at x y

theorem QuantifierFree.unitForm_correct (p : QuantifierFree (n+1)) (x : Vec n) :
    (∃ y : Nat, p.holds (Fin.cases y x)) ↔ ∃ y : Int, 0 ≤ y ∧ p.unitForm.holds x y := by
  constructor
  · rintro ⟨y,hy⟩
    have nonneg : 0 ≤ (p.scaleHead : Int)*(y : Int) := Int.mul_nonneg (by omega) (by omega)
    exact ⟨_,nonneg,(p.unitForm_at x y).mpr hy⟩
  · rintro ⟨v,nonneg,h⟩
    have parts : (p.map (LinearAtom.unitize p.scaleHead)).holds (fun a : UnitAtom n => a.holds x v) ∧
        (p.scaleHead : Int) ∣ v := by
      simpa [unitForm,UnitForm.holds,BooleanForm.holds,UnitAtom.holds,UnitSlope.apply,LinearKind.holds] using h
    obtain ⟨k,eq⟩ := parts.2
    have sign : 0 ≤ k := by
      have pPos : 0 < (p.scaleHead : Int) := by have h := p.scaleHead_pos; omega
      rw [eq,Int.mul_comm,Int.mul_nonneg_iff_of_pos_right pPos] at nonneg
      exact nonneg
    refine ⟨k.toNat,(p.unitForm_at x k.toNat).mp ?_⟩
    rw [Int.toNat_of_nonneg sign,← eq]
    exact h

end AckermannBVASS
