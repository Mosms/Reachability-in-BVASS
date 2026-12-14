import AckermannBVASS.PresburgerResidues

namespace AckermannBVASS

def UnitAtom.substitute (a : UnitAtom n) (y : AffineTerm n) : LinearAtom n :=
  ⟨match a.slope with
    | .zero => a.offset
    | .plus => y.add a.offset
    | .minus => (y.scale (-1)).add a.offset,
    a.kind⟩

theorem UnitAtom.substitute_correct (a : UnitAtom n) (y : AffineTerm n) (x : Vec n) :
    (a.substitute y).holds x ↔ a.holds x (y.value x) := by
  cases h : a.slope <;>
    simp [LinearAtom.holds,UnitAtom.substitute,UnitAtom.holds,h,UnitSlope.apply]

def UnitForm.candidate (p : UnitForm n) (y : AffineTerm n) : QuantifierFree n :=
  .and (.atom ⟨y.scale (-1),.weak⟩) (p.map (fun a => a.substitute y))

theorem UnitForm.candidate_correct (p : UnitForm n) (y : AffineTerm n) (x : Vec n) :
    (p.candidate y).holds x ↔ 0 ≤ y.value x ∧ p.holds x (y.value x) := by
  change (LinearKind.weak.holds ((y.scale (-1)).value x) ∧
    BooleanForm.holds (fun a => LinearAtom.holds a x) (p.map (fun a => a.substitute y))) ↔ _
  rw [BooleanForm.holds_map]
  refine and_congr ?_ (BooleanForm.holds_congr p (fun a _ => a.substitute_correct y x))
  simp [LinearKind.holds]

def UnitForm.samples (p : UnitForm n) : List (AffineTerm n) :=
  p.cuts.flatMap fun b => (List.range p.period).map fun r => b.add (AffineTerm.const n (r : Int))

def UnitForm.eliminate (p : UnitForm n) : QuantifierFree n :=
  BooleanForm.any (p.samples.map p.candidate)

theorem UnitForm.eliminate_correct (p : UnitForm n) (x : Vec n) :
    p.eliminate.holds x ↔ ∃ y : Int, 0 ≤ y ∧ p.holds x y := by
  unfold UnitForm.eliminate QuantifierFree.holds
  rw [BooleanForm.any_correct]
  constructor
  · rintro ⟨f,mem,h⟩
    obtain ⟨term,_,rfl⟩ := List.mem_map.mp mem
    exact ⟨term.value x,(p.candidate_correct term x).mp h⟩
  · rintro ⟨y,nonnegative,holds⟩
    obtain ⟨b,hb,r,hr,q,h⟩ := p.sample x y nonnegative
    let term := b.add (AffineTerm.const n (r : Int))
    have eval : term.value x = b.value x+(r : Int) := by simp [term]
    have mem : term ∈ p.samples := List.mem_flatMap.mpr
      ⟨b,hb,List.mem_map.mpr ⟨r,List.mem_range.mpr hr,rfl⟩⟩
    refine ⟨p.candidate term,List.mem_map.mpr ⟨term,mem,rfl⟩,(p.candidate_correct term x).mpr ?_⟩
    rw [eval]
    exact ⟨q,h.mp holds⟩

def QuantifierFree.eliminateHead (p : QuantifierFree (n+1)) : QuantifierFree n :=
  p.unitForm.eliminate

theorem QuantifierFree.eliminateHead_correct (p : QuantifierFree (n+1)) (x : Vec n) :
    p.eliminateHead.holds x ↔ ∃ y : Nat, p.holds (Fin.cases y x) :=
  (p.unitForm.eliminate_correct x).trans (p.unitForm_correct x).symm

def Presburger.eliminateQuantifiers : Presburger n → QuantifierFree n
  | .le a b => .atom ⟨⟨a,b⟩,.weak⟩
  | .equal a b => .atom ⟨⟨a,b⟩,.equal⟩
  | .congruent a b m => .atom ⟨⟨a,b⟩,.congruence m⟩
  | .and a b => .and a.eliminateQuantifiers b.eliminateQuantifiers
  | .or a b => .or a.eliminateQuantifiers b.eliminateQuantifiers
  | .not a => .not a.eliminateQuantifiers
  | .existsNat a => a.eliminateQuantifiers.eliminateHead

theorem Presburger.eliminateQuantifiers_correct (p : Presburger n) (x : Vec n) :
    p.eliminateQuantifiers.holds x ↔ p.holds x := by
  induction p with
  | le | equal | congruent => rfl
  | and a b ihA ihB => exact and_congr (ihA x) (ihB x)
  | or a b ihA ihB => exact or_congr (ihA x) (ihB x)
  | not a ih => exact not_congr (ih x)
  | existsNat p ih =>
    change p.eliminateQuantifiers.eliminateHead.holds x ↔ ∃ y : Nat, p.holds (Fin.cases y x)
    rw [QuantifierFree.eliminateHead_correct]
    exact exists_congr (fun y => ih (Fin.cases y x))

def Presburger.check (p : Presburger n) (x : Vec n) : Bool :=
  p.eliminateQuantifiers.test x

theorem Presburger.check_correct (p : Presburger n) (x : Vec n) :
    p.check x = true ↔ p.holds x :=
  (p.eliminateQuantifiers.test_correct x).trans (p.eliminateQuantifiers_correct x)

def QuantifierFree.witnessHead (p : QuantifierFree (n+1)) (x : Vec n) : Option Nat :=
  let F := p.unitForm
  let f := fun y => (F.candidate y).test x
  let decode := fun y : AffineTerm n => (y.value x / (p.scaleHead : Int)).toNat
  (F.samples.find? f).map decode

theorem QuantifierFree.witnessHead_correct (p : QuantifierFree (n+1)) (x : Vec n) :
    (∀ y, p.witnessHead x = some y → p.holds (Fin.cases y x)) ∧
      (p.witnessHead x = none ↔ ∀ y, ¬ p.holds (Fin.cases y x)) := by
  let F := p.unitForm
  let f := fun y => (F.candidate y).test x
  let decode := fun y : AffineTerm n => (y.value x / (p.scaleHead : Int)).toNat
  have findTest (y : AffineTerm n) : f y = true ↔ 0 ≤ y.value x ∧ F.holds x (y.value x) :=
    ((F.candidate y).test_correct x).trans (F.candidate_correct y x)
  change (∀ y, (F.samples.find? f).map decode = some y → _) ∧
    ((F.samples.find? f).map decode = none ↔ _)
  cases eq : F.samples.find? f with
  | none =>
    refine ⟨?_,⟨?_,fun _ => rfl⟩⟩
    · intro _ impossible
      cases impossible
    · intro _ y hy
      obtain ⟨v,nonneg,full⟩ := (p.unitForm_correct x).mp ⟨y,hy⟩
      obtain ⟨a,ha,r,hr,pos,inside⟩ := F.sample x v nonneg
      let t := a.add (AffineTerm.const n (r : Int))
      have candidate : t ∈ F.samples := List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr
        ⟨r,List.mem_range.mpr hr,rfl⟩⟩
      have ht : f t = true := (findTest _).mpr (by simpa [t] using And.intro pos (inside.mp full))
      exact (List.find?_eq_none.mp eq t candidate) ht
  | some e =>
    have works := (findTest e).mp (List.find?_some eq)
    have nonneg := works.1
    have accepted := works.2
    have residue : (p.scaleHead : Int) ∣ e.value x := by
      have h : (UnitAtom.mk .plus (AffineTerm.const n 0) (.congruence p.scaleHead)).holds x (e.value x) :=
        accepted.2
      simpa [UnitAtom.holds,UnitSlope.apply,LinearKind.holds] using h
    have whole : (p.scaleHead : Int)*(e.value x / (p.scaleHead : Int)) = e.value x :=
      Int.mul_ediv_cancel_of_dvd residue
    have divNonneg : 0 ≤ e.value x / (p.scaleHead : Int) :=
      Int.ediv_nonneg nonneg (by omega)
    let y := (e.value x / (p.scaleHead : Int)).toNat
    have yValue : (p.scaleHead : Int)*(y : Int) = e.value x := by
      simpa [y,Int.toNat_of_nonneg divNonneg] using whole
    have hy : p.holds (Fin.cases y x) := (p.unitForm_at x y).mp (yValue.symm ▸ accepted)
    refine ⟨?_,?_⟩
    · intro v hv
      have e : y = v := Option.some.inj hv
      exact e ▸ hy
    · constructor
      · intro impossible
        cases impossible
      · intro wrong
        exact False.elim (wrong y hy)

end AckermannBVASS
