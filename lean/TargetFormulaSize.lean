import TargetFormula
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Arity Encoding

def bvassTime (D a n : Nat) := F (2*D-1) (budget (2*D-2) a n)

theorem budget_le_bvass_time_after_composition (hd : 2 ≤ D) (a b n : Nat) :
    budget D b (bvassTime D a n) ≤ bvassTime D (a+b) n := by
  unfold bvassTime
  rw [show 2*D-1 = 2*D-2+1 by omega]
  apply Nat.le_trans (mono (by omega : D ≤ 2*D-2) (Nat.le_refl _) (Nat.le_refl _))
  unfold budget
  rw [iterate_add (F _) a b]
  exact afterTop ..

theorem elementary_budget_le_bvass_time (hd : 2 ≤ D) (n : Nat) (a b : Nat) :
    budget 2 a n ≤ bvassTime D (a+b) n :=
  Nat.le_trans (mono (by omega : 2 ≤ 2*D-2) (Nat.le_add_right ..) (Nat.le_refl _))
    (Nat.le_trans (Nat.le_succ _) (F_ge_succ ..))

def targetFormulaWidth (s : Nat) := s+(s+s*2+1+s)+1+mergeSize (s+s) (s*2+2)+1

theorem target_formula_width_exp_elementary : Elementary id (fun s => 2^targetFormulaWidth s) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold targetFormulaWidth mergeSize; elem_nat

theorem target_formula_size (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ a, ∀ {n s} {S : PlainSystem Nat D} (p : Nat) (x : Vec D),
      TableSize (budget 2 n s) (Arity.prepare D S p) → norm x ≤ budget 2 n s →
      formulaCost (targetFormula ok S p x) ≤ bvassTime D (n+a) s := by
  obtain ⟨l,h⟩ := root_formula_width hd ok
  obtain ⟨j,g⟩ := target_formula_width_exp_elementary
  refine ⟨l+j,?_⟩
  intro n s S p x ht nx
  let B := bvassTime D (n+l) s
  have le := elementary_budget_le_bvass_time hd s n l
  have root := h (prepare_binary D S p) ht (number (support (splitRules S) (.inl p)) (.inl p))
  have big : F (2*D-1) (budget (2*D-2) l (budget 2 n s)) ≤ B := by
    apply F_arg_mono
    unfold budget; rw [iterate_add (F _) n l]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have db : D ≤ B := Nat.le_trans ht.dim le
  have a : Width (targetFormulaWidth B) (targetFormula ok S p x) := by
    unfold targetFormula restrictTo
    apply ((root.up big).join (point_size x (Nat.le_trans nx le)) (vector_size _ _) _).up
    unfold targetFormulaWidth mergeSize
    width_mono
  rw [← Nat.add_assoc]
  exact Nat.le_trans ((formulaCost_le _).mpr a.size) (Nat.le_trans (g B)
    (Nat.le_trans (mono hd (Nat.le_refl _) (Nat.le_refl _)) (budget_le_bvass_time_after_composition hd (n+l) j s)))

theorem input_formula_size (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ a, ∀ w, formulaCost (inputFormula ok w) ≤ bvassTime D a w.length := by
  obtain ⟨k,g⟩ := decoded_table
  obtain ⟨a,f⟩ := target_formula_size hd ok
  refine ⟨k+a,?_⟩
  intro w
  have reject : formulaCost (rejectForm D) = 0 := rfl
  have aux {d} (S : PlainSystem Nat d) (p : Nat) (x : Vec d)
      (h : TableSize (budget 2 k w.length) (Arity.prepare d S p))
      (l : norm x ≤ budget 2 k w.length) :
      formulaCost (targetFormulaAtDimension ok S p x) ≤ bvassTime D (k+a) w.length := by
    by_cases eq : d = D
    · subst d; simpa [targetFormulaAtDimension] using f p x h l
    simp [targetFormulaAtDimension,eq,reject]
  unfold inputFormula
  cases e : decode w with
  | none => exact Nat.zero_le _
  | some r =>
    dsimp only
    cases s : system? r with
    | none => exact Nat.zero_le _
    | some S =>
      cases u : target? r with
      | none => exact Nat.zero_le _
      | some t =>
        obtain ⟨p,x⟩ := t
        exact aux S p x (g S p x e s u).1 (g S p x e s u).2



theorem target_formula_and_colour_bounds (hd : 2 ≤ D) :
    ∃ k, ∃ ok : ScaleOK D k, ∃ a, ∀ w,
      let B := bvassTime D a w.length
      (decideByFormula ok w = true ↔ Encoding.language (some D) w) ∧
      formulaCost (inputFormula ok w) ≤ B ∧
      Good B (Family.formula (pathsWithClock D) (inputFormula ok w)) := by
  obtain ⟨k,ok⟩ := scale_exists hd
  obtain ⟨l,h⟩ := input_formula_size hd ok
  obtain ⟨j,f⟩ := formula_bounds D
  rw [Nat.max_eq_right hd] at f
  refine ⟨k,ok,l+j,?_⟩
  intro w B
  have g := budget_le_bvass_time_after_composition hd l j w.length
  exact ⟨decide_by_formula_correct ok w,Nat.le_trans (h w) (Nat.le_trans (LinearBVASS.grow ..) g),
    (f _ ((formulaCost_le _).mp (h w))).1.up g⟩

end AckermannBVASS.Joint.Effective.Geometric
