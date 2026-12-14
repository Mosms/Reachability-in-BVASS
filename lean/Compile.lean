import Levels

namespace AckermannBVASS.Rows
open Rank Spine Trees Relations

variable (T : Table D d q) (Z : Fin q → Vec d → Prop)
local notation "G" => grammar (system T) Z
variable (solve : Unary.Solver D d) (le : d ≤ D)
include solve le in
theorem close_spec (U : Unary.Input D d q) (A : Sets D d q) (r : Fin q) (z : Vec d) :
    (applyTo (Unary.compile solve U le) A r).atVec z ↔
    ∃ p x, (A p).atVec x ∧ Path (Unary.graph U) p x r z := by
  simp only [applyTo_spec,Unary.compile_correct]

theorem single_step (p r : Fin q) (x z : Vec d) :
    step (Unary.graph (singles T)) p r x z ↔
    ∃ a, (G).unary p r a ∧ ∀ j, (z j : Int) = (x j : Int) + a j := by
  simp only [step_spec,Move,singles_spec,grammar]

theorem initial (A : Sets D d q) (ha : ∀ r x, (A r).atVec x ↔ Z r x) :
    Level (G) 0 (applyTo (Unary.compile solve (singles T) le) (seed T A)) := by
  intro r z
  rw [close_spec]
  simp only [seed_spec T Z A ha]
  constructor
  · rintro ⟨p,x,h,t⟩
    have b : AtMost (G) 0 p x := .start h
    clear h
    induction t with
    | nil => exact b
    | cons e _ ih =>
      obtain ⟨_,rule,eq⟩ := (single_step T Z ..).mp e
      exact ih (.one rule b eq)
  · intro t
    generalize eq : 0 = k at t
    induction t with
    | start h => exact ⟨_,_,h,.nil⟩
    | up => contradiction
    | two => contradiction
    | one rule _ h ih =>
      obtain ⟨p,x,b,u⟩ := ih eq
      exact ⟨p,x,b,u.trans (.cons ((single_step T Z ..).mpr ⟨_,rule,h⟩) .nil)⟩

theorem first (I : Sets D d q) (init : Level (G) 0 I) :
    Level (G) 1 (applyTo (Unary.compile solve (extendRows T id I) le) I) := by
  intro r z
  rw [close_spec]
  unfold Level at init
  simp only [init]
  constructor
  · rintro ⟨p,x,h,t⟩
    have b : AtMost (G) 1 p x := .up h
    clear h
    induction t with
    | nil => exact b
    | cons e _ ih =>
      rcases (extended T Z ..).mp e with ⟨_,rule,eq⟩ | ⟨i,_,_,slot,ok,eq⟩
      · exact ih (.one rule b eq)
      · exact ih (.two slot b ((init i _).mp ok) eq)
  · intro t
    generalize eq : 1 = k at t
    induction t with
    | start => contradiction
    | up h =>
      cases eq
      exact ⟨_,_,h,.nil⟩
    | one rule _ h ih =>
      obtain ⟨p,x,b,u⟩ := ih eq
      exact ⟨p,x,b,u.trans (.cons ((extended T Z ..).mpr (.inl ⟨_,rule,h⟩)) .nil)⟩
    | @two p s r a k x y z slot _ side h ih _ =>
      cases eq
      obtain ⟨u,v,b,path⟩ := ih rfl
      exact ⟨u,v,b,path.trans (.cons ((extended T Z ..).mpr
        (.inr ⟨s,a,y,slot,(init s y).mpr side,h⟩)) .nil)⟩

variable {T Z}
variable {C : Palette (grammar (system T) Z) m}

def frozenRows (T : Table D d q) {Z : Fin q → Vec d → Prop} (C : Palette (grammar (system T) Z) m) :=
  extendRows T (fun i => (C i).state) (fun i => point D (C i).base)

theorem fixed (cover : Covers C) :
    Core (sideNetwork cover 1 (by decide)) (Unary.compile solve (frozenRows T C) le) := by
  intro p r x z
  rw [Unary.compile_correct]
  constructor
  · intro t
    have aux {u v} (path : Path (Unary.graph (frozenRows T C)) u v r z)
        (b : Run (sideNetwork cover 1 (by decide)) p x 0 u v) :
        Run (sideNetwork cover 1 (by decide)) p x 0 r z := by
      clear t
      induction path with
      | nil => exact b
      | cons e _ ih =>
        unfold frozenRows at e
        rcases (extended T Z ..).mp e with ⟨_,rule,eq⟩ | ⟨i,_,_,slot,ok,eq⟩
        · exact ih (.edge b rule (fun j => by simpa [zero] using eq j))
        · obtain rfl := (point_spec ..).mp ok
          exact ih (.frozen (i := i) b slot eq)
    exact aux t .nil
  · intro t
    generalize eq : 0 = k at t
    induction t with
    | nil => exact .nil
    | free => contradiction
    | edge _ rule h ih =>
      exact (ih eq).trans (.cons ((extended T Z ..).mpr
        (.inl ⟨_,rule,fun j => by simpa [zero] using h j⟩)) .nil)
    | @frozen _ _ _ i _ _ _ _ slot h ih =>
      exact (ih eq).trans (.cons ((extended T Z ..).mpr
        (.inr ⟨i,_,_,slot,(point_spec ..).mpr rfl,h⟩)) .nil)

def compile (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    {Z : Fin q → Vec d → Prop} (A : Sets D d q) (C : Palette (grammar (system T) Z) m) :=
  let I := applyTo (Unary.compile solve (singles T) le) (seed T A)
  let J := applyTo (Unary.compile solve (extendRows T id I) le) I
  layers C (pairs T) (Unary.compile solve (frozenRows T C) le) I J (limit C)

theorem compile_correct (bin : Binary (system T)) (zok : ∀ p x, Z p x → Reach (system T) p x)
    (A : Sets D d q) (ha : ∀ p x, (A p).atVec x ↔ Z p x)
    (cover : Covers C) (p : Fin q) (x : Vec d) :
    (compile solve le T A C p).atVec x ↔ Reach (system T) p x := by
  have init := initial T Z solve le A ha
  exact roots bin zok cover (pairs_spec T Z) (fixed solve le cover) init (first T Z solve le _ init) p x

end AckermannBVASS.Rows
