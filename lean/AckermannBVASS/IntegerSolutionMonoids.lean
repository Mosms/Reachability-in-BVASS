import AckermannBVASS.PresburgerAntichains
import AckermannBVASS.ColourOperations

namespace AckermannBVASS

def AffineTerm.homogeneous (a : AffineTerm n) : AffineTerm n := ⟨a.coefficients,0⟩

theorem AffineTerm.value_add_args (a : AffineTerm n) (x y : Vec n) :
    a.value (AckermannBVASS.add x y) = a.value x + a.homogeneous.value y := by
  have sums (r : Nat) (a b : Fin r → Int) :
      (List.ofFn fun j => a j+b j).sum = (List.ofFn a).sum + (List.ofFn b).sum := by
    induction r with
    | zero => simp
    | succ r ih =>
      simp only [List.ofFn_succ,List.sum_cons,ih]
      omega
  simp only [AffineTerm.value,AffineTerm.homogeneous,affine,AckermannBVASS.add,
    Int.natCast_add,Int.mul_add,sums,Int.zero_add]
  omega

theorem AffineTerm.homogeneous_add (a : AffineTerm n) (x y : Vec n) :
    a.homogeneous.value (AckermannBVASS.add x y) = a.homogeneous.value x + a.homogeneous.value y :=
  a.homogeneous.value_add_args x y

theorem add_subtract_eq {x y : Vec n} (h : dominates x y) : add y (subtract x y) = x := by
  funext j
  have le := h j
  simp only [add,subtract]
  omega

def Presburger.vectorZero (n : Nat) : Presburger n :=
  Presburger.all ((List.finRange n).map fun j => .equal (coordinateRow j) 0)

theorem Presburger.vectorZero_correct (x : Vec n) : (Presburger.vectorZero n).holds x ↔ x = zero n := by
  rw [vectorZero,all_correct]
  constructor
  · intro h
    funext j
    have hj := h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    change affine (coordinateRow j) 0 x = 0 at hj
    rw [affine_coordinateRow] at hj
    simp [zero] at *
    omega
  · rintro rfl f mem
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp mem
    simp [Presburger.holds,affine_coordinateRow,zero]

abbrev EquationSystem (n : Nat) := List (AffineTerm n)

namespace EquationSystem

def holds (E : EquationSystem n) (x : Vec n) : Prop := ∀ a ∈ E, a.value x = 0

def formula (E : EquationSystem n) : Presburger n :=
  Presburger.all (E.map fun a => .equal a.coefficients a.constant)

theorem formula_correct (E : EquationSystem n) (x : Vec n) :
    E.formula.holds x ↔ E.holds x := by
  rw [formula,Presburger.all_correct]
  constructor
  · exact fun h a ha => h _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h p hp
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
    exact h a ha

def homogeneous (E : EquationSystem n) : Prop := ∀ a ∈ E, a.constant = 0

def cycles (E : EquationSystem n) : EquationSystem n := E.map AffineTerm.homogeneous

theorem cycles_holds (E : EquationSystem n) (x : Vec n) :
    E.cycles.holds x ↔ ∀ a ∈ E, a.homogeneous.value x = 0 := by
  constructor
  · exact fun h a ha => h _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro h a ha
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp ha
    exact h b mem

theorem solution_add {E : EquationSystem n} {x y : Vec n} (hx : E.holds x) (hy : E.cycles.holds y) :
    E.holds (add x y) := by
  intro a ha
  rw [AffineTerm.value_add_args,hx _ ha,(E.cycles_holds y).mp hy a ha]
  rfl

theorem cycle_add {E : EquationSystem n} {x y : Vec n} (hx : E.cycles.holds x) (hy : E.cycles.holds y) :
    E.cycles.holds (add x y) := by
  apply (E.cycles_holds _).mpr
  intro a ha
  rw [AffineTerm.homogeneous_add,(E.cycles_holds x).mp hx a ha,(E.cycles_holds y).mp hy a ha]
  rfl

theorem cycle_zero (E : EquationSystem n) : E.cycles.holds (zero n) := by
  apply (E.cycles_holds _).mpr
  intro a _
  have sumZero (k : Nat) : (List.ofFn (fun _ : Fin k => (0 : Int))).sum = 0 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [List.ofFn_succ,ih]
  simp [AffineTerm.value,AffineTerm.homogeneous,affine,zero,sumZero]

theorem solution_subtract {E : EquationSystem n} {x y : Vec n}
    (hx : E.holds x) (hy : E.holds y) (le : dominates x y) :
    E.cycles.holds (subtract x y) := by
  apply (E.cycles_holds _).mpr
  intro a ha
  have add_back := a.value_add_args y (subtract x y)
  rw [add_subtract_eq le,hx a ha,hy a ha] at add_back
  omega

theorem cycle_subtract {E : EquationSystem n} {x y : Vec n}
    (hx : E.cycles.holds x) (hy : E.cycles.holds y) (le : dominates x y) :
    E.cycles.holds (subtract x y) := by
  apply (E.cycles_holds _).mpr
  intro a ha
  have add_back := a.homogeneous_add y (subtract x y)
  rw [add_subtract_eq le,(E.cycles_holds x).mp hx a ha,(E.cycles_holds y).mp hy a ha] at add_back
  omega

def bases (E : EquationSystem n) : List (Vec n) := E.formula.minimalPoints

def periods (E : EquationSystem n) : List (Vec n) :=
  (Presburger.and E.cycles.formula (.not (Presburger.vectorZero n))).minimalPoints

theorem bases_correct (E : EquationSystem n) (x : Vec n) :
    x ∈ E.bases ↔ Minimal E.holds x := by
  rw [bases,Presburger.minimalPoints_correct]
  unfold Minimal
  exact and_congr (E.formula_correct x) (forall_congr' (fun y =>
    imp_congr (E.formula_correct y) Iff.rfl))

theorem periods_correct (E : EquationSystem n) (x : Vec n) :
    x ∈ E.periods ↔ Minimal (fun y => E.cycles.holds y ∧ y ≠ zero n) x := by
  rw [periods,Presburger.minimalPoints_correct]
  have eq (z : Vec n) : (Presburger.and E.cycles.formula (.not (Presburger.vectorZero n))).holds z ↔
      E.cycles.holds z ∧ z ≠ zero n :=
    and_congr (E.cycles.formula_correct z) (not_congr (Presburger.vectorZero_correct z))
  unfold Minimal
  exact and_congr (eq x) (forall_congr' (fun y => imp_congr (eq y) Iff.rfl))

theorem sum_periods_valid (E : EquationSystem n) (xs : List (Vec n))
    (all : ∀ v ∈ xs, v ∈ E.periods) : E.cycles.holds (sumList xs) := by
  induction xs with
  | nil => exact E.cycle_zero
  | cons x xs ih =>
    rw [sumList_cons]
    exact cycle_add ((E.periods_correct x).mp (all x (by simp))).1.1
      (ih (fun v hv => all v (by simp [hv])))

theorem subtract_total_lt {x y : Vec n} (le : dominates x y) (nz : y ≠ zero n) :
    total (subtract x y) < total x := by
  have lower : dominates x (subtract x y) := fun j => Nat.sub_le ..
  have ⟨bound,eq⟩ := total_mono_strict lower
  by_cases equal : total (subtract x y) = total x
  · have same := eq equal
    apply False.elim
    apply nz
    funext j
    have result := congrFun (add_subtract_eq le) j
    rw [same] at result
    simp only [add,zero] at result ⊢
    omega
  · omega

theorem cycle_periods (E : EquationSystem n) (x : Vec n) (hx : E.cycles.holds x) :
    ∃ ps : List (Vec n), (∀ p ∈ ps, p ∈ E.periods) ∧ sumList ps = x := by
  induction size : total x using Nat.strongRecOn generalizing x with
  | ind s ih =>
    classical
    by_cases zero : x = AckermannBVASS.zero n
    · exact ⟨[],by simp,zero.symm⟩
    · obtain ⟨v,minimal,le⟩ := dominated_minimal (P := fun x => E.cycles.holds x ∧ x ≠ AckermannBVASS.zero n)
        (x := x) ⟨hx,zero⟩
      have lt := subtract_total_lt le minimal.1.2
      rw [size] at lt
      obtain ⟨ps,mem,eq⟩ := ih _ lt _ (cycle_subtract hx minimal.1.1 le) rfl
      refine ⟨v::ps,?_ ,by rw [sumList_cons,eq,add_subtract_eq le]⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | more
      · exact (E.periods_correct _).mpr minimal
      · exact mem a more

end EquationSystem

theorem monoidSum_of_mem (P : List (Vec n)) (v : Vec n) (mem : v ∈ P) :
    ∃ a : Fin P.length → Nat, monoidSum P a = v := by
  induction P with
  | nil => cases mem
  | cons p P ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · refine ⟨Fin.cases 1 (fun _ => 0),?_⟩
      rw [monoidSum_cons]
      change add (nsmul 1 v) (monoidSum P (fun _ => 0)) = v
      rw [monoidSum_zero]
      funext j
      simp [nsmul,add,zero]
    · obtain ⟨a,h⟩ := ih rest
      refine ⟨Fin.cases 0 a,?_⟩
      rw [monoidSum_cons]
      have f : (fun i => Fin.cases 0 a i.succ) = a := by funext j; rfl
      rw [f,h]
      funext j
      simp [nsmul,add]

theorem monoidSum_from_list (P xs : List (Vec n)) (mem : ∀ v ∈ xs, v ∈ P) :
    ∃ c : Fin P.length → Nat, monoidSum P c = sumList xs := by
  induction xs with
  | nil => exact ⟨fun _ => 0,monoidSum_zero P⟩
  | cons v xs ih =>
    obtain ⟨a,ha⟩ := monoidSum_of_mem P v (mem v (by simp))
    obtain ⟨b,hb⟩ := ih (fun x hx => mem x (by simp [hx]))
    exact ⟨fun i => a i+b i,by rw [monoidSum_add,ha,hb,sumList_cons]⟩

theorem monoidSum_to_list (P : List (Vec n)) (c : Fin P.length → Nat) :
    ∃ xs : List (Vec n), (∀ v ∈ xs, v ∈ P) ∧ sumList xs = monoidSum P c := by
  induction P with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons p P ih =>
    have repeated (k : Nat) : sumList (List.replicate k p) = nsmul k p := by
      induction k with
      | zero => funext j; simp [sumList,nsmul]
      | succ k hk =>
        rw [List.replicate_succ,sumList_cons,hk]
        funext j
        simp [add,nsmul,Nat.add_mul,Nat.add_comm]
    obtain ⟨xs,mem,eq⟩ := ih (fun j => c j.succ)
    refine ⟨List.replicate (c 0) p ++ xs,?_ ,?_⟩
    · intro v hv
      rcases List.mem_append.mp hv with rep | other
      · have e := List.eq_of_mem_replicate rep
        simp [e]
      · exact List.mem_cons_of_mem _ (mem v other)
    · rw [sumList_append,repeated,eq,monoidSum_cons]

def EquationSystem.semilinear (E : EquationSystem n) : LinearPresentation n :=
  E.bases.map fun b => (b,E.periods)

theorem EquationSystem.semilinear_correct (E : EquationSystem n) (x : Vec n) :
    E.semilinear.holds x ↔ E.holds x := by
  constructor
  · rintro ⟨chart,mem,coefficients,h⟩
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    obtain ⟨xs,all,eq⟩ := monoidSum_to_list E.periods coefficients
    rw [h,← eq]
    exact EquationSystem.solution_add ((E.bases_correct b).mp hb).1 (E.sum_periods_valid xs all)
  · intro hx
    obtain ⟨b,small,le⟩ := dominated_minimal hx
    obtain ⟨ps,mem,eq⟩ := E.cycle_periods _ (EquationSystem.solution_subtract hx small.1 le)
    obtain ⟨c,h⟩ := monoidSum_from_list E.periods ps mem
    refine ⟨(b,E.periods),List.mem_map.mpr ⟨b,(E.bases_correct b).mpr small,rfl⟩,c,?_⟩
    change x = add b (monoidSum E.periods c)
    rw [h,eq,add_subtract_eq le]

end AckermannBVASS
