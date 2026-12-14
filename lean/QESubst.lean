import QEBoundary
namespace AckermannBVASS.QE

structure Sample (n : Nat) where
  term : AffineTerm n
  den : Nat

def Sample.sub (s : Sample n) (a : LinearAtom (n+1)) : LinearAtom n :=
  ⟨(s.term.scale (a.term.coefficients 0)).add (a.term.tail.scale s.den),a.kind.scale s.den⟩

def test (p : QuantifierFree (n+1)) (s : Sample n) : QuantifierFree n :=
  if s.den = 0 then .bottom else
    .and (.atom ⟨s.term.scale (-1),.weak⟩) (.and (.atom ⟨s.term,.congruence s.den⟩)
      (p.map s.sub))

theorem subst_correct (p : QuantifierFree (n+1)) (s : Sample n) (x : Vec n) (y : Nat)
    (pos : 0 < s.den) (eq : s.term.value x = (s.den:Int)*y) :
    QuantifierFree.holds (p.map s.sub) x ↔ p.holds (Fin.cases y x) := by
  unfold QuantifierFree.holds
  rw [BooleanForm.holds_map]
  apply BooleanForm.holds_congr
  intro a _
  unfold LinearAtom.holds
  rw [← LinearKind.scale_iff pos a.kind]
  simp only [Sample.sub,AffineTerm.value_add,AffineTerm.value_scale,eq,AffineTerm.value_head_tail,
    Int.mul_add,Int.mul_left_comm (a.term.coefficients 0) (s.den:Int)]

theorem test_correct (p : QuantifierFree (n+1)) (s : Sample n) (x : Vec n) :
    (test p s).holds x ↔ 0 < s.den ∧ ∃ y : Nat,
      s.term.value x = (s.den:Int)*y ∧ p.holds (Fin.cases y x) := by
  unfold test
  split
  · rename_i e; simp [QuantifierFree.holds,BooleanForm.holds,e]
  rename_i ne
  have pos : 0 < s.den := Nat.pos_of_ne_zero ne
  change (LinearKind.weak.holds ((s.term.scale (-1)).value x) ∧
    (s.den:Int) ∣ s.term.value x ∧ QuantifierFree.holds (p.map s.sub) x) ↔ _
  rw [LinearKind.holds,AffineTerm.value_scale,Int.neg_one_mul,show -s.term.value x ≤ 0 ↔ 0 ≤ s.term.value x by omega]
  constructor
  · rintro ⟨l,⟨a,e⟩,t⟩
    rw [e] at l
    rw [Int.mul_comm] at l
    have z : 0 ≤ a := (Int.mul_nonneg_iff_of_pos_right (by omega : 0 < (s.den:Int))).mp l
    have g : s.term.value x = (s.den:Int)*a.toNat := by rw [Int.toNat_of_nonneg z,e]
    exact ⟨pos,a.toNat,g,(subst_correct p s x _ pos g).mp t⟩
  · rintro ⟨_,y,e,t⟩
    exact ⟨by rw [e]; exact Int.mul_nonneg (by omega) (by omega),
      ⟨_,e⟩,(subst_correct p s x _ pos e).mpr t⟩

def root (a : LinearAtom (n+1)) (r : Int) : Sample n :=
  let t := (a.term.tail.scale (-1)).add (.const n r)
  ⟨if a.term.coefficients 0 < 0 then t.scale (-1) else t,(a.term.coefficients 0).natAbs⟩

theorem root_correct (a : LinearAtom (n+1)) (x : Vec n) (y : Nat) :
    let s := root a (a.term.value (Fin.cases y x))
    s.term.value x = (s.den:Int)*y := by
  simp only [root,AffineTerm.value_head_tail]
  split
  · rename_i h
    rw [show ((a.term.coefficients 0).natAbs:Int) = -a.term.coefficients 0 by omega]
    simp only [AffineTerm.value_scale,AffineTerm.value_add,AffineTerm.value_const,
      Int.neg_mul]; omega
  · rename_i h
    rw [show ((a.term.coefficients 0).natAbs:Int) = a.term.coefficients 0 by omega]
    simp only [AffineTerm.value_scale,AffineTerm.value_add,AffineTerm.value_const,Int.neg_one_mul]
    omega
end AckermannBVASS.QE
