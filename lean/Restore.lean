import Grading

namespace AckermannBVASS.Restore
open Rows Relations Rank Pipeline

def insert (j : Fin (d+1)) (v : Nat) (F : Form D d) : Form D (d+1) :=
  F.join (point D (fun _ : Fin 1 => v)) (Presburger.all [])
    (insertCoordinate j (Fin.natAdd d (0 : Fin 1)) (Fin.castAdd 1))

theorem insert_spec (j : Fin (d+1)) (v : Nat) (F : Form D d) (x : Vec (d+1)) :
    (insert j v F).atVec x ↔ x j = v ∧ F.atVec (dropCoordinate j x) := by
  rw [insert,Form.join_spec]
  simp only [point_spec]
  have eq (u : Vec d) : project
      (insertCoordinate j (Fin.natAdd d (0 : Fin 1)) (Fin.castAdd 1))
      (pack u (fun _ : Fin 1 => v)) = insertCoordinate j v u := by
    funext i
    by_cases h : i = j <;> simp [project,insertCoordinate,h]
  constructor
  · rintro ⟨a,b,⟨ha,rfl⟩,_,rfl⟩
    rw [eq,drop_insert]
    exact ⟨by simp [insertCoordinate],ha⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,_,⟨h,rfl⟩,by simp [Presburger.all_correct],by rw [eq,insert_drop]⟩

abbrev FamilyAt (D d q B : Nat) := Fin (d+1) → Fin q × Fin (B+1) → Form D d

def restore (F : FamilyAt D d q B) (p : Fin q) :=
  Form.union (List.finRange (d+1)) fun j =>
    Form.union (List.finRange (B+1)) fun v => insert j v.val (F j (p,v))

theorem restore_spec (F : FamilyAt D d q B) (p : Fin q) (x : Vec (d+1)) :
    (restore F p).atVec x ↔
    ∃ j, x j ≤ B ∧ (F j (p,capState B (x j))).atVec (dropCoordinate j x) := by
  simp only [restore,Form.union_spec,List.mem_finRange,true_and,insert_spec]
  constructor
  · rintro ⟨j,v,h,ok⟩
    have le : x j ≤ B := by omega
    have eq : capState B (x j) = v := Fin.ext ((capState_val le).trans h)
    exact ⟨j,le,by rwa [eq]⟩
  · rintro ⟨j,le,h⟩
    exact ⟨j,_,(capState_val le).symm,h⟩

def labelsOf (T : Table D d q) : List (LabelledRule (Fin q) d) :=
  T.map fun t => ⟨t.1,t.2.body⟩

theorem same (T : Table D d q) : labelledSystem (labelsOf T) = system T := by
  simp [labelledSystem,labelsOf,system,Function.comp_def,Form.atVec]

theorem dim (T : Table D d q) : ∀ r ∈ labelsOf T, r.label.BoundedDimension D := by
  intro r h
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp h
  exact t.2.dim

structure Answer (D : Nat) (rs : List (LabelledRule Q d)) where
  form : Q → Form D d
  exactAt : ∀ p x, (form p).atVec x ↔ Reach (labelledSystem rs) p x

abbrev SolveLower (D d q B : Nat) :=
  ∀ rs : List (LabelledRule (Fin q × Fin (B+1)) d),
    (∀ r ∈ rs, r.label.BoundedDimension D) → Binary (labelledSystem rs) → Answer D rs

variable (T : Table D (d+1) q) (b : Nat)

def cap := cutoff (d+1) q (Height.loss T) b - 1

theorem projected_binary (bin : Binary (system T)) (j : Fin (d+1)) (B : Nat) :
    Binary (labelledSystem (projectRules j B (labelsOf T))) := by
  intro r hr
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hr
  obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp hu
  obtain ⟨v,_,h⟩ := List.mem_flatMap.mp h
  obtain ⟨cs,_,rfl⟩ := List.mem_map.mp h
  rw [← same T] at bin
  have n : t.transition.children.length ≤ 2 := bin _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
  simp only [projectRule,List.length_zip]
  omega

def copies (bin : Binary (system T)) (lower : SolveLower D d q (cap T b)) : FamilyAt D d q (cap T b) :=
  fun j => (lower (projectRules j (cap T b) (labelsOf T))
    (projectRules_dim (dim T) j (cap T b)) (projected_binary T bin j _)).form

theorem correct (bin : Binary (system T)) (solve : Unary.Solver D (d+1)) (lower : SolveLower D d q (cap T b))
    (fail : Height.cover solve T p (fun _ => b) = false) (x : Vec (d+1)) :
    (restore (copies T b bin lower) p).atVec x ↔ Reach (system T) p x := by
  have loss : maxNegative (S := labelledSystem (labelsOf T)) (Height.loss T) := by
    rw [same]; exact Height.loss_bound T
  have no : ∀ y, Reach (labelledSystem (labelsOf T)) p y → ¬ ∀ j, b ≤ y j := by
    rw [same]
    intro y hy large
    have h := (Height.cover_spec solve T p (fun _ => b)).mpr ⟨y,hy,large⟩
    exact Bool.noConfusion (fail.symm.trans h)
  rw [restore_spec,← same T,projection_of_failed_cover (by unfold Height.loss; omega) loss no]
  apply exists_congr
  intro j
  exact and_congr_right fun _ => (lower _ (projectRules_dim (dim T) j (cap T b)) (projected_binary T bin j _)).exactAt _ _

end AckermannBVASS.Restore
