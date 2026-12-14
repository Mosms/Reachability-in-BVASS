import RootFormulas
import StackCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Arity Encoding

def targetFormula (ok : ScaleOK D k) (S : PlainSystem Nat D) (p : Nat) (x : Vec D) :=
  let g := rootFormulas ok (Arity.prepare D S p) (prepare_binary D S p)
  restrictTo (g.form (number (support (splitRules S) (.inl p)) (.inl p))) x

theorem target_formula_sat_iff_reach (ok : ScaleOK D k) (S : PlainSystem Nat D) (p : Nat) (x : Vec D) :
    (∃ y, (targetFormula ok S p x).atVec y) ↔ Reach S.labelled p x := by
  unfold targetFormula
  simp only [restrict_spec,Reindex.Full.spec,prepare_iff]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

def rejectForm (D : Nat) : Form D D := Form.union ([] : List Nat) fun _ => Form.trivial D D

def targetFormulaAtDimension (ok : ScaleOK D k) (S : PlainSystem Nat d) (p : Nat) (x : Vec d) : Form D D :=
  if eq : d = D then targetFormula ok (eq ▸ S) p (eq ▸ x) else rejectForm D

def inputFormula (ok : ScaleOK D k) (w : List Bool) : Form D D :=
  match decode w with
  | none => rejectForm D
  | some r =>
    match system? r, target? r with
    | some S,some (p,x) => targetFormulaAtDimension ok S p x
    | _,_ => rejectForm D

theorem reject_false (D : Nat) : ¬ ∃ x, (rejectForm D).atVec x := by
  simp [rejectForm,Form.union_spec]

theorem target_formula_sat_iff_dimension_and_reach (ok : ScaleOK D k) (S : PlainSystem Nat d) (p : Nat) (x : Vec d) :
    (∃ y, (targetFormulaAtDimension ok S p x).atVec y) ↔ d = D ∧ Reach S.labelled p x := by
  by_cases e : d = D
  · subst d; simp [targetFormulaAtDimension,target_formula_sat_iff_reach]
  simp [targetFormulaAtDimension,e,reject_false]

theorem input_formula_sat_iff_language (ok : ScaleOK D k) (w : List Bool) :
    (∃ x, (inputFormula ok w).atVec x) ↔ Encoding.language (some D) w := by
  rw [← reachability_program_correct ok w]
  unfold inputFormula Pipeline.run
  cases decode w with
  | none => simp [reject_false]
  | some r =>
    dsimp only
    unfold Pipeline.runRaw
    cases system? r with
    | none => cases target? r <;> simp [reject_false]
    | some S =>
      cases target? r with
      | none => simp [reject_false]
      | some y => cases y; simp [target_formula_sat_iff_dimension_and_reach,Pipeline.dispatch_spec]

def decideByFormula (ok : ScaleOK D k) (w : List Bool) :=
  (Height.witness (Family.solver (pathsWithClock D)) (inputFormula ok w)).isSome

theorem decide_by_formula_correct (ok : ScaleOK D k) (w : List Bool) :
    decideByFormula ok w = true ↔ Encoding.language (some D) w := by
  unfold decideByFormula
  rw [Height.witness_spec,input_formula_sat_iff_language]

end AckermannBVASS.Joint.Effective.Geometric
