import AckermannBVASS.PathFormula

namespace AckermannBVASS

structure AffineTerm (n : Nat) where
  coefficients : Effect n
  constant : Int

namespace AffineTerm

def value (e : AffineTerm n) (x : Vec n) : Int := affine e.coefficients e.constant x

def const (n : Nat) (v : Int) : AffineTerm n := ⟨fun _ => 0,v⟩

def add (a b : AffineTerm n) : AffineTerm n :=
  ⟨fun j => a.coefficients j+b.coefficients j,a.constant+b.constant⟩

def scale (k : Int) (a : AffineTerm n) : AffineTerm n :=
  ⟨fun j => k*a.coefficients j,k*a.constant⟩

def tail (a : AffineTerm (n+1)) : AffineTerm n :=
  ⟨fun j => a.coefficients j.succ,a.constant⟩

@[simp] theorem value_const (n : Nat) (v : Int) (x : Vec n) : (const n v).value x = v := by
  unfold value const affine
  have z (n : Nat) : (List.ofFn (fun _ : Fin n => (0 : Int))).sum = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.ofFn_succ,ih]
  simp [z]

@[simp] theorem value_add (a b : AffineTerm n) (x : Vec n) :
    (a.add b).value x = a.value x + b.value x := by
  have distribute {m : Nat} (u v : Fin m → Int) :
      (List.ofFn fun j => u j + v j).sum = (List.ofFn u).sum + (List.ofFn v).sum := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [List.ofFn_succ,List.sum_cons,ih]
      omega
  simp only [value,add,affine,Int.add_mul,distribute]
  omega

@[simp] theorem value_scale (k : Int) (a : AffineTerm n) (x : Vec n) :
    (a.scale k).value x = k*a.value x := by
  have distribute {m : Nat} (u : Fin m → Int) :
      (List.ofFn fun j => k*u j).sum = k*(List.ofFn u).sum := by
    induction m with
    | zero => simp
    | succ m ih => simp [List.ofFn_succ,ih,Int.mul_add]
  simp only [value,scale,affine,Int.mul_assoc,distribute,Int.mul_add]

theorem value_head_tail (a : AffineTerm (n+1)) (x : Vec n) (v : Nat) :
    a.value (Fin.cases v x) = a.coefficients 0*(v : Int)+a.tail.value x := by
  simp only [value,tail,affine,List.ofFn_succ,List.sum_cons,Fin.cases_zero,Fin.cases_succ]
  omega

end AffineTerm

inductive LinearKind where
  | weak
  | equal
  | congruence (modulus : Nat)

namespace LinearKind

def holds : LinearKind → Int → Prop
  | .weak,v => v ≤ 0
  | .equal,v => v = 0
  | .congruence m,v => (m : Int) ∣ v

def check : LinearKind → Int → Bool
  | .weak,v => decide (v ≤ 0)
  | .equal,v => decide (v = 0)
  | .congruence m,v => decide ((m : Int) ∣ v)

theorem check_iff (r : LinearKind) (z : Int) : r.check z = true ↔ r.holds z := by
  cases r <;> simp [check,holds]

/-- A zero modulus is equality. Positive moduli are multiplied along with the atom. -/
def scale (k : Nat) : LinearKind → LinearKind
  | .weak => .weak
  | .equal => .equal
  | .congruence 0 => .equal
  | .congruence (m+1) => .congruence (k*(m+1))

theorem scale_iff {k : Nat} (pos : 0 < k) (r : LinearKind) (v : Int) :
    (r.scale k).holds ((k : Int)*v) ↔ r.holds v := by
  have positive : 0 < (k : Int) := by omega
  have nonzero : (k : Int) ≠ 0 := by omega
  cases r with
  | weak =>
    change (k : Int)*v ≤ 0 ↔ v ≤ 0
    rw [← Int.neg_nonneg,← Int.mul_neg,Int.mul_comm (k : Int) (-v),Int.mul_nonneg_iff_of_pos_right positive,
      Int.neg_nonneg]
  | equal =>
    change (k : Int)*v = 0 ↔ v = 0
    simpa using (Int.mul_eq_mul_left_iff (a := v) (b := 0) nonzero)
  | congruence m =>
    cases m with
    | zero =>
      change (k : Int)*v = 0 ↔ (0 : Int) ∣ v
      simpa using (Int.mul_eq_mul_left_iff (a := v) (b := 0) nonzero)
    | succ m =>
      change (↑(k*(m+1)) : Int) ∣ (k : Int)*v ↔ (↑(m+1) : Int) ∣ v
      rw [Int.natCast_mul,Int.mul_dvd_mul_iff_left nonzero]

end LinearKind

structure LinearAtom (n : Nat) where
  term : AffineTerm n
  kind : LinearKind

def LinearAtom.holds (a : LinearAtom n) (x : Vec n) : Prop := a.kind.holds (a.term.value x)

inductive BooleanForm (α : Type) where
  | atom (a : α)
  | top
  | bottom
  | and (a b : BooleanForm α)
  | or (a b : BooleanForm α)
  | not (a : BooleanForm α)

namespace BooleanForm

def holds (check : α → Prop) : BooleanForm α → Prop
  | .atom a => check a
  | .top => True
  | .bottom => False
  | .and a b => a.holds check ∧ b.holds check
  | .or a b => a.holds check ∨ b.holds check
  | .not a => ¬ a.holds check

def evaluate (check : α → Bool) : BooleanForm α → Bool
  | .atom a => check a
  | .top => true
  | .bottom => false
  | .and a b => a.evaluate check && b.evaluate check
  | .or a b => a.evaluate check || b.evaluate check
  | .not a => !a.evaluate check

def map (f : α → β) : BooleanForm α → BooleanForm β
  | .atom a => .atom (f a)
  | .top => .top
  | .bottom => .bottom
  | .and a b => .and (a.map f) (b.map f)
  | .or a b => .or (a.map f) (b.map f)
  | .not a => .not (a.map f)

def atoms : BooleanForm α → List α
  | .atom a => [a]
  | .top | .bottom => []
  | .and a b | .or a b => a.atoms ++ b.atoms
  | .not a => a.atoms

theorem holds_map (f : α → β) (check : β → Prop) (p : BooleanForm α) :
    (p.map f).holds check ↔ p.holds (fun a => check (f a)) := by
  induction p <;> simp_all [map,holds]

theorem evaluate_correct (check : α → Bool) (p : BooleanForm α) :
    p.evaluate check = true ↔ p.holds (fun a => check a = true) := by
  induction p <;> simp_all [evaluate,holds,← Bool.not_eq_true]

theorem holds_congr (p : BooleanForm α) {P R : α → Prop}
    (h : ∀ a ∈ p.atoms, P a ↔ R a) : p.holds P ↔ p.holds R := by
  induction p with
  | atom a => exact h a (by simp [atoms])
  | top => rfl
  | bottom => rfl
  | and a b ihA ihB =>
    exact and_congr (ihA (fun v hv => h v (List.mem_append_left _ hv)))
      (ihB (fun v hv => h v (List.mem_append_right _ hv)))
  | or a b ihA ihB =>
    exact or_congr (ihA (fun v hv => h v (List.mem_append_left _ hv)))
      (ihB (fun v hv => h v (List.mem_append_right _ hv)))
  | not a ih => exact not_congr (ih h)

def any (fs : List (BooleanForm α)) : BooleanForm α := fs.foldr .or .bottom

theorem any_correct (fs : List (BooleanForm α)) (P : α → Prop) :
    (BooleanForm.any fs).holds P ↔ ∃ f ∈ fs, f.holds P := by
  induction fs with
  | nil => simp [any,holds]
  | cons f fs ih =>
    change (f.holds P ∨ (any fs).holds P) ↔ _
    rw [ih]
    constructor
    · rintro (h | ⟨g,hg,ok⟩)
      · exact ⟨f,List.mem_cons_self,h⟩
      · exact ⟨g,List.mem_cons_of_mem _ hg,ok⟩
    · rintro ⟨g,hg,ok⟩
      rcases List.mem_cons.mp hg with rfl | tail
      · exact .inl ok
      · exact .inr ⟨g,tail,ok⟩

end BooleanForm

abbrev QuantifierFree (n : Nat) := BooleanForm (LinearAtom n)

def QuantifierFree.holds (p : QuantifierFree n) (x : Vec n) : Prop :=
  BooleanForm.holds (fun a : LinearAtom n => a.holds x) p

def QuantifierFree.test (p : QuantifierFree n) (x : Vec n) : Bool :=
  p.evaluate fun a => a.kind.check (a.term.value x)

theorem QuantifierFree.test_correct (p : QuantifierFree n) (x : Vec n) : p.test x = true ↔ p.holds x := by
  rw [QuantifierFree.test,BooleanForm.evaluate_correct]
  exact BooleanForm.holds_congr p (fun a _ => a.kind.check_iff _)

end AckermannBVASS
