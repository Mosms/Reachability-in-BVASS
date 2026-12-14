import AckermannBVASS.PresburgerNormalization

namespace AckermannBVASS

def UnitAtom.breakpoints (a : UnitAtom n) : List (AffineTerm n) :=
  match a.slope with
  | .zero => []
  | .plus => [a.offset.scale (-1),(a.offset.scale (-1)).add (AffineTerm.const n 1)]
  | .minus => [a.offset,a.offset.add (AffineTerm.const n 1)]

def UnitAtom.period (a : UnitAtom n) : Nat :=
  match a.kind with
  | .congruence (m+1) => m+1
  | _ => 1

theorem UnitAtom.period_pos (a : UnitAtom n) : 0 < a.period := by
  unfold UnitAtom.period
  split <;> omega

def UnitForm.cuts (p : UnitForm n) : List (AffineTerm n) :=
  AffineTerm.const n 0 :: p.atoms.flatMap UnitAtom.breakpoints

def UnitForm.period (p : UnitForm n) : Nat := (p.atoms.map UnitAtom.period).prod

theorem UnitForm.period_pos (p : UnitForm n) : 0 < p.period := by
  apply nat_prod_positive
  intro n hn
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hn
  exact a.period_pos

private theorem before_boundary {a b v : Int} (ordered : a ≤ b)
    (gap : ¬ (a < v ∧ v ≤ b)) : (a < v ↔ b < v) := by
  omega

private theorem UnitAtom.periodic {a : UnitAtom n} (x : Vec n) {u v : Int}
    (slope : a.slope ≠ .zero) (modulus : a.kind = .congruence (r+1))
    (divisor : (a.period : Int) ∣ v-u) : a.holds x v ↔ a.holds x u := by
  let A := a.slope.apply v + a.offset.value x
  let B := a.slope.apply u + a.offset.value x
  have modulusEq : a.period = r+1 := by simp [UnitAtom.period,modulus]
  have diff : (a.period : Int) ∣ A-B := by
    cases hs : a.slope
    · exact False.elim (slope hs)
    · have eq : A-B = v-u := by simp [A,B,hs,UnitSlope.apply]; omega
      rwa [eq]
    · have eq : A-B = -(v-u) := by simp [A,B,hs,UnitSlope.apply]; omega
      rw [eq]
      exact Int.dvd_neg.mpr divisor
  have left : a.holds x v ↔ ((a.period : Int) ∣ A) := by simp [UnitAtom.holds,modulus,modulusEq,LinearKind.holds,A]
  have right : a.holds x u ↔ ((a.period : Int) ∣ B) := by simp [UnitAtom.holds,modulus,modulusEq,LinearKind.holds,B]
  rw [left,right]
  exact ⟨fun h => by have d := Int.dvd_sub h diff; rwa [show A-(A-B) = B by omega] at d,
    fun h => by have d := Int.dvd_add diff h; simpa using d⟩

theorem UnitAtom.preserves (a : UnitAtom n) (x : Vec n) {u v : Int}
    (order : u ≤ v) (periodic : (a.period : Int) ∣ v-u)
    (noCross : ∀ b ∈ a.breakpoints, ¬ (u < b.value x ∧ b.value x ≤ v)) :
    a.holds x v ↔ a.holds x u := by
  have positiveMod : ∀ m, a.kind = .congruence (m+1) →
      a.slope ≠ .zero → (a.holds x v ↔ a.holds x u) :=
    fun _ h slope => UnitAtom.periodic x slope h periodic
  cases slope : a.slope
  · simp [UnitAtom.holds,slope,UnitSlope.apply]
  · have p₁ : u < -a.offset.value x ↔ v < -a.offset.value x := by
      have h := noCross (a.offset.scale (-1)) (by simp [breakpoints,slope])
      simpa using before_boundary order h
    have p₂ : u < -a.offset.value x+1 ↔ v < -a.offset.value x+1 := by
      have h := noCross ((a.offset.scale (-1)).add (AffineTerm.const n 1)) (by simp [breakpoints,slope])
      simpa using before_boundary order h
    cases h : a.kind with
    | weak => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds]; omega
    | equal => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds]; omega
    | congruence m =>
      cases m with
      | zero => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds,Int.natCast_zero,Int.zero_dvd]; omega
      | succ m => exact positiveMod m h (by simp [slope])
  · have p₁ : u < a.offset.value x ↔ v < a.offset.value x := by
      have h := noCross a.offset (by simp [breakpoints,slope])
      exact before_boundary order h
    have p₂ : u < a.offset.value x+1 ↔ v < a.offset.value x+1 := by
      have h := noCross (a.offset.add (AffineTerm.const n 1)) (by simp [breakpoints,slope])
      simpa using before_boundary order h
    cases h : a.kind with
    | weak => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds]; omega
    | equal => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds]; omega
    | congruence m =>
      cases m with
      | zero => simp only [UnitAtom.holds,slope,UnitSlope.apply,h,LinearKind.holds,Int.natCast_zero,Int.zero_dvd]; omega
      | succ m => exact positiveMod m h (by simp [slope])

theorem UnitForm.preserves (p : UnitForm n) (x : Vec n) {u v : Int}
    (order : u ≤ v) (periodic : (p.period : Int) ∣ v-u)
    (noCross : ∀ b ∈ p.cuts, ¬ (u < b.value x ∧ b.value x ≤ v)) :
    p.holds x v ↔ p.holds x u := by
  apply BooleanForm.holds_congr
  intro a mem
  have divisor : a.period ∣ p.period := nat_dvd_prod (List.mem_map.mpr ⟨a,mem,rfl⟩)
  have intDivisor : (a.period : Int) ∣ (p.period : Int) := by
    obtain ⟨k,h⟩ := divisor
    exact ⟨k,by exact_mod_cast h⟩
  exact a.preserves x order (Int.dvd_trans intDivisor periodic)
    (fun b hb => noCross b (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨a,mem,hb⟩)))

def intMaximum (xs : List Int) : Int := xs.foldr max 0

theorem intMaximum_nonneg (xs : List Int) : 0 ≤ intMaximum xs := by
  induction xs with
  | nil => decide
  | cons _ _ ih => exact Int.le_trans ih (Int.le_max_right ..)

private theorem intMaximum_le (xs : List Int) (v : Int) (hv : 0 ≤ v) (all : ∀ x ∈ xs, x ≤ v) :
    intMaximum xs ≤ v := by
  induction xs with
  | nil => exact hv
  | cons a l ih => exact Int.max_le.mpr ⟨all a (by simp),ih (fun b hb => all b (by simp [hb]))⟩

theorem le_intMaximum (xs : List Int) {v : Int} (mem : v ∈ xs) : v ≤ intMaximum xs := by
  induction xs with
  | nil => cases mem
  | cons a l ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Int.le_max_left ..
    · exact Int.le_trans (ih h) (Int.le_max_right ..)

private theorem intMaximum_attained (xs : List Int) : intMaximum xs = 0 ∨ intMaximum xs ∈ xs := by
  induction xs with
  | nil => exact .inl rfl
  | cons a l ih =>
    change max a (intMaximum l) = 0 ∨ max a (intMaximum l) ∈ a::l
    by_cases h : intMaximum l ≤ a
    · rw [Int.max_eq_left h]
      exact .inr List.mem_cons_self
    · rw [Int.max_eq_right (by omega)]
      exact ih.imp id (List.mem_cons_of_mem _)

/-- A satisfying integer can be moved to one tested residue after a
    breakpoint without changing any atom. -/
theorem UnitForm.sample (p : UnitForm n) (x : Vec n) (y : Int) (hy : 0 ≤ y) :
    ∃ a ∈ p.cuts, ∃ r < p.period, 0 ≤ a.value x+(r : Int) ∧
      (p.holds x y ↔ p.holds x (a.value x+(r : Int))) := by
  let cuts := p.cuts.map (fun a => a.value x)
  let eligible := cuts.filter (fun v => decide (v ≤ y))
  let cutoff := intMaximum eligible
  have cutNonneg : 0 ≤ cutoff := intMaximum_nonneg eligible
  have cutBound : cutoff ≤ y := intMaximum_le eligible y hy (fun v hv =>
    of_decide_eq_true (List.mem_filter.mp hv).2)
  have atCut : cutoff ∈ cuts := by
    rcases intMaximum_attained eligible with z | mem
    · change cutoff = 0 at z
      rw [z]
      exact List.mem_map.mpr ⟨AffineTerm.const n 0,List.mem_cons_self,by simp⟩
    · exact (List.mem_filter.mp mem).1
  obtain ⟨term,termMem,value⟩ := List.mem_map.mp atCut
  let M := (p.period : Int)
  let r := (y-cutoff)%M
  have modPos : 0 < M := by have h := p.period_pos; omega
  have rNonneg : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have rSmall : r < M := Int.emod_lt_of_pos _ modPos
  have rLe : r ≤ y-cutoff := by
    have identity := Int.emod_add_mul_ediv (y-cutoff) M
    have positive := Int.mul_nonneg (Int.le_of_lt modPos)
      (Int.ediv_nonneg (by omega : 0 ≤ y-cutoff) (Int.le_of_lt modPos))
    change r + M*((y-cutoff)/M) = y-cutoff at identity
    omega
  let z := cutoff+r
  have zdvd : M ∣ y-z := by
    refine ⟨(y-cutoff)/M,?_⟩
    have e := Int.emod_add_mul_ediv (y-cutoff) M
    change r + M * ((y-cutoff)/M) = y-cutoff at e
    change y-(cutoff+r) = _
    omega
  have no (a : AffineTerm n) (mem : a ∈ p.cuts) : ¬ (z < a.value x ∧ a.value x ≤ y) := by
    rintro ⟨bigger,smaller⟩
    have in' : a.value x ∈ eligible := List.mem_filter.mpr
      ⟨List.mem_map.mpr ⟨a,mem,rfl⟩,by simp [smaller]⟩
    have le := le_intMaximum eligible in'
    change a.value x ≤ cutoff at le
    omega
  have atomIff := p.preserves x (show z ≤ y by change cutoff+r ≤ y; omega) zdvd no
  have rCast : (r.toNat : Int) = r := Int.toNat_of_nonneg rNonneg
  refine ⟨term,termMem,r.toNat,by omega,?_ ,?_⟩
  · rw [value,rCast]
    omega
  · rw [value,rCast]
    exact atomIff

end AckermannBVASS
