import AckermannBVASS.IntegerSolutionMonoids

namespace AckermannBVASS

def LinearAtom.leNeg (a : LinearAtom n) : LinearAtom n :=
  ⟨(a.term.scale (-1)).add (AffineTerm.const n 1),.weak⟩

def LinearAtom.ltZero (a : LinearAtom n) : LinearAtom n :=
  ⟨a.term.add (AffineTerm.const n 1),.weak⟩

def LinearAtom.shift (a : LinearAtom n) (r : Nat) : LinearAtom n :=
  ⟨a.term.add (AffineTerm.const n (-(r : Int))),a.kind⟩

def LinearAtom.complement (a : LinearAtom n) : List (LinearAtom n) :=
  match a.kind with
  | .weak => [a.leNeg]
  | .equal | .congruence 0 => [a.ltZero,a.leNeg]
  | .congruence (m+1) => ((List.range (m+1)).filter (fun r => r != 0)).map a.shift

theorem LinearAtom.leNeg_correct (a : LinearAtom n) (x : Vec n) :
    a.leNeg.holds x ↔ 0 < a.term.value x := by
  simp [leNeg,LinearAtom.holds,LinearKind.holds]
  omega

theorem LinearAtom.ltZero_correct (a : LinearAtom n) (x : Vec n) :
    a.ltZero.holds x ↔ a.term.value x < 0 := by
  simp [ltZero,LinearAtom.holds,LinearKind.holds]
  omega

theorem LinearAtom.complement_correct (a : LinearAtom n) (x : Vec n) :
    (∃ b ∈ a.complement, b.holds x) ↔ ¬ a.holds x := by
  unfold complement
  cases h : a.kind with
  | weak =>
    simp [LinearAtom.holds,LinearKind.holds,h,leNeg,Int.not_le]
    omega
  | equal =>
    simp [LinearAtom.holds,LinearKind.holds,h,ltZero,leNeg]
    omega
  | congruence m =>
    cases m with
    | zero =>
      simp [LinearAtom.holds,LinearKind.holds,h,ltZero,leNeg]
      omega
    | succ m =>
      let M : Int := (m+1 : Nat)
      let v := a.term.value x
      have mPos : 0 < M := by omega
      simp only [LinearAtom.holds,h,LinearKind.holds]
      change (∃ b ∈ ((List.range (m+1)).filter (fun r => r != 0)).map a.shift, b.holds x) ↔ ¬ M ∣ v
      constructor
      · rintro ⟨b,mem,holds⟩ bad
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        obtain ⟨inRange,nz⟩ := List.mem_filter.mp hr
        have small := List.mem_range.mp inRange
        have pos : 0 < r := Nat.pos_of_ne_zero (by simpa using nz)
        have q : M ∣ (v-(r : Int)) := by
          simpa [LinearAtom.holds,LinearKind.holds,shift,h,Int.sub_eq_add_neg,v,M] using holds
        have d := Int.dvd_sub bad q
        have dr : M ∣ (r : Int) := by rwa [show v-(v-(r : Int)) = (r : Int) by omega] at d
        have zero := Int.dvd_iff_emod_eq_zero.mp dr
        have modEq := Int.emod_eq_of_lt (show 0 ≤ (r : Int) by omega) (show (r : Int) < M by omega)
        omega
      · intro notDvd
        let r := (v%M).toNat
        have nonneg : 0 ≤ v%M := Int.emod_nonneg _ (by omega)
        have rEq : (r : Int) = v%M := Int.toNat_of_nonneg nonneg
        have small := Int.emod_lt_of_pos v mPos
        have nz : r ≠ 0 := by
          intro z
          apply notDvd (Int.dvd_iff_emod_eq_zero.mpr (by omega))
        have mem : r ∈ ((List.range (m+1)).filter (fun r => r != 0)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),by simpa using nz⟩
        refine ⟨a.shift r,List.mem_map.mpr ⟨r,mem,rfl⟩,?_⟩
        change (a.kind).holds (((a.term.add (AffineTerm.const n (-(r : Int)))).value x))
        rw [h]
        simp only [LinearKind.holds,AffineTerm.value_add,AffineTerm.value_const]
        change M ∣ v + -(r : Int)
        refine ⟨v/M,?_⟩
        have equation := Int.emod_add_mul_ediv v M
        omega

abbrev Conjunction (n : Nat) := List (LinearAtom n)
abbrev Disjunction (n : Nat) := List (Conjunction n)

def Conjunction.holds (xs : Conjunction n) (x : Vec n) : Prop := ∀ a ∈ xs, a.holds x

def Disjunction.holds (xs : Disjunction n) (x : Vec n) : Prop := ∃ a ∈ xs, Conjunction.holds a x

def Disjunction.intersect (p q : Disjunction n) : Disjunction n :=
  p.flatMap fun a => q.map (a ++ ·)

theorem Disjunction.intersect_correct (p q : Disjunction n) (x : Vec n) :
    (p.intersect q).holds x ↔ p.holds x ∧ q.holds x := by
  constructor
  · rintro ⟨c,mem,all⟩
    obtain ⟨a,ha,rem⟩ := List.mem_flatMap.mp mem
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rem
    exact ⟨⟨a,ha,fun r hr => all r (List.mem_append_left _ hr)⟩,
      ⟨b,hb,fun r hr => all r (List.mem_append_right _ hr)⟩⟩
  · rintro ⟨⟨a,ha,allA⟩,⟨b,hb,allB⟩⟩
    exact ⟨a++b,List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩,
      fun r hr => (List.mem_append.mp hr).elim (allA r) (allB r)⟩

theorem Disjunction.append_correct (p q : Disjunction n) (x : Vec n) :
    (show Disjunction n from p++q).holds x ↔ p.holds x ∨ q.holds x := by
  constructor
  · rintro ⟨c,mem,h⟩
    exact (List.mem_append.mp mem).elim (fun hc => .inl ⟨c,hc,h⟩) (fun hc => .inr ⟨c,hc,h⟩)
  · rintro (⟨c,mem,h⟩ | ⟨c,mem,h⟩)
    · exact ⟨c,List.mem_append_left _ mem,h⟩
    · exact ⟨c,List.mem_append_right _ mem,h⟩

def QuantifierFree.disjuncts (sign : Bool) : QuantifierFree n → Disjunction n
  | .atom a => if sign then [[a]] else a.complement.map (fun b => [b])
  | .top => if sign then [[]] else []
  | .bottom => if sign then [] else [[]]
  | .and p q => if sign then (disjuncts sign p).intersect (disjuncts sign q)
    else disjuncts sign p ++ disjuncts sign q
  | .or p q => if sign then disjuncts sign p ++ disjuncts sign q
    else (disjuncts sign p).intersect (disjuncts sign q)
  | .not p => disjuncts (!sign) p

theorem QuantifierFree.disjuncts_correct (p : QuantifierFree n) (sign : Bool) (x : Vec n) :
    (QuantifierFree.disjuncts sign p).holds x ↔ if sign then p.holds x else ¬ p.holds x := by
  classical
  induction p generalizing sign with
  | atom a =>
    cases sign with
    | true => simp [disjuncts,QuantifierFree.holds,BooleanForm.holds,Disjunction.holds,Conjunction.holds]
    | false =>
      simp only [disjuncts,QuantifierFree.holds,BooleanForm.holds,Disjunction.holds,
        Bool.false_eq_true,↓reduceIte,← a.complement_correct]
      constructor
      · rintro ⟨l,mem,ok⟩
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
        exact ⟨b,hb,ok b List.mem_cons_self⟩
      · rintro ⟨b,hb,ok⟩
        exact ⟨[b],List.mem_map.mpr ⟨b,hb,rfl⟩,by simpa [Conjunction.holds] using ok⟩
  | top | bottom =>
    cases sign <;> simp [disjuncts,QuantifierFree.holds,BooleanForm.holds,Disjunction.holds,Conjunction.holds]
  | and p q hp hq =>
    cases sign <;> simp [disjuncts,Disjunction.append_correct,Disjunction.intersect_correct,hp,hq,
      QuantifierFree.holds,BooleanForm.holds] <;> grind
  | or p q hp hq =>
    cases sign <;> simp [disjuncts,Disjunction.append_correct,Disjunction.intersect_correct,hp,hq,
      QuantifierFree.holds,BooleanForm.holds,not_or]
  | not p ih =>
    cases sign <;> simp [disjuncts,ih,QuantifierFree.holds,BooleanForm.holds]

end AckermannBVASS
