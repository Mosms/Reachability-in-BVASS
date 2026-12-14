import Pattern

namespace AckermannBVASS.LabelWord
open Rows Rank Relations Invariant

abbrev Letter (D d q : Nat) := Transition (Fin q) d × Form D d

def legal (t : Letter D d q) : Presburger d :=
  if t.1.children.isEmpty then
    Presburger.all ((List.finRange d).map fun j =>
      .le (fun i => -coordinateRow j i) (-t.1.update j))
  else (.all [])

def label (t : Letter D d q) : Form D d :=
  t.2.join (Form.trivial D 0) ((legal t).rename (Fin.castAdd 0)) (Fin.castAdd 0)

theorem label_spec (t : Letter D d q) (x : Vec d) :
    (label t).atVec x ↔ t.2.atVec x ∧
      (t.1.children = [] → ∀ j, 0 ≤ addEffect t.1.update (intVec x) j) := by
  have unit (j : Fin d) : Eliminate.dot (coordinateRow j) (intVec x) = (x j : Int) := by
    simpa [affine,Eliminate.dot,weightedEffect,intVec] using affine_coordinateRow j 0 x
  have check : (legal t).holds x ↔
      (t.1.children = [] → ∀ j, 0 ≤ addEffect t.1.update (intVec x) j) := by
    unfold legal
    split
    · rename_i e
      have emp := List.isEmpty_iff.mp e
      simp only [Presburger.all_correct,List.forall_mem_map,List.mem_finRange,forall_const,
        Presburger.holds,Charts.eval,unit,emp,addEffect,intVec]
      exact forall_congr' fun j => by omega
    · rename_i e
      simp [Presburger.all_correct,show t.1.children ≠ [] from fun h => e (by rw [h]; rfl)]
  rw [← check,label,Form.join_spec]
  simp only [Form.trivial_ok,and_true,Presburger.rename_correct,pack_l]
  constructor
  · rintro ⟨u,v,h,g,rfl⟩
    rw [show project (Fin.castAdd 0) (pack u v) = u from funext fun j => pack_l ..]
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨x,zero _,h,g,funext fun j => (pack_l ..).symm⟩

abbrev Word (D d q : Nat) := List (Letter D d q)

abbrev width : Word D d q → Nat
  | [] => 0
  | _::L => d + width L

def labels : (L : Word D d q) → Form D (width L)
  | [] => Form.trivial D 0
  | t::L => (label t).join (labels L) (.all []) id

theorem cons (t : Letter D d q) (L : Word D d q) (x : Vec d) (y : Vec (width L)) :
    (labels (t::L)).atVec (pack x y) ↔ (label t).atVec x ∧ (labels L).atVec y := by
  rw [labels,Form.join_spec]
  constructor
  · rintro ⟨u,v,h,_,eq⟩
    obtain ⟨rfl,rfl⟩ := pack_eq.mp eq
    exact h
  · intro h; exact ⟨x,y,h,by simp [Presburger.all_correct],rfl⟩

def updates : (L : Word D d q) → Vec (width L) → List (Effect d)
  | [],_ => []
  | t::L,z => addEffect t.1.update (intVec (project (Fin.castAdd (width L)) z)) ::
      updates L (project (Fin.natAdd d) z)

theorem update_cons (t : Letter D d q) (L : Word D d q) (x : Vec d) (y : Vec (width L)) :
    updates (t::L) (pack x y) = addEffect t.1.update (intVec x) :: updates L y := by
  change addEffect t.1.update (intVec (project (Fin.castAdd (width L)) (pack x y))) ::
    updates L (project (Fin.natAdd d) (pack x y)) = _
  rw [show project (Fin.castAdd (width L)) (pack x y) = x from funext fun _ => pack_l ..,
    show project (Fin.natAdd d) (pack x y) = y from funext fun _ => pack_r ..]

end AckermannBVASS.LabelWord
