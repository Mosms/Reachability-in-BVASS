import Reduction
import Branch

namespace AckermannBVASS.Strata
open Rows Rank Trees Spine Relations

variable {G : Grammar Q d}

def Graded (G : Grammar Q d) (g : Q → Nat) :=
  (∀ p r a, G.unary p r a → g p ≤ g r) ∧
  ∀ p s r a, G.pair p s r a → g p ≤ g r ∧ g s ≤ g r ∧ (g p < g r ∨ g s < g r)

theorem bounded (g : Q → Nat) (graded : Graded G g) (t : AtMost G h p x) :
    AtMost G (g p) p x := by
  induction t with
  | start b => exact (AtMost.start b).weaken (Nat.zero_le _)
  | up _ ih => exact ih
  | one e _ eq ih => exact .one e (ih.weaken (graded.1 _ _ _ e)) eq
  | @two p s r a k x y z slot _ _ eq left right =>
    have h : g p ≤ g r ∧ g s ≤ g r ∧ (g p < g r ∨ g s < g r) := by
      rcases slot with h | h
      · exact graded.2 _ _ _ _ h
      · obtain ⟨hs,hp,e⟩ := graded.2 _ _ _ _ h
        exact ⟨hp,hs,e.symm⟩
    generalize g r = n at *
    cases n with
    | zero => omega
    | succ n =>
      rcases h.2.2 with a | a
      · exact .two slot.symm (right.weaken h.2.1) (left.weaken (by omega))
          (fun j => by have := eq j; omega)
      · exact .two slot (left.weaken h.1) (right.weaken (by omega)) eq

variable (T : Table D d q) (Z : Fin q → Vec d → Prop)
variable (solve : Unary.Solver D d) (le : d ≤ D)

def grow (I : Sets D d q) :=
  applyTo (Unary.compile solve (extendRows T id I) le) I

theorem nextLevel (I : Sets D d q) (init : Level (grammar (system T) Z) n I) :
    Level (grammar (system T) Z) (n+1) (grow T solve le I) := by
  intro r z
  rw [grow,close_spec]
  unfold Level at init
  simp only [init]
  constructor
  · rintro ⟨p,x,h,t⟩
    have b := h.up
    clear h
    induction t with
    | nil => exact b
    | cons e _ ih =>
      rcases (extended T Z ..).mp e with ⟨_,rule,eq⟩ | ⟨i,_,_,slot,ok,eq⟩
      · exact ih (.one rule b eq)
      · exact ih (.two slot b ((init i _).mp ok) eq)
  · intro t
    generalize eq : n+1 = k at t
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

def empty (D d q : Nat) : Sets D d q := fun _ => Form.union ([] : List (Form D d)) id

def levels : Nat → Sets D d q
  | 0 => applyTo (Unary.compile solve (singles T) le) (seed T (empty D d q))
  | k+1 => grow T solve le (levels k)

theorem levels_spec (k : Nat) : Level (grammar (system T) (fun _ _ => False)) k
    (levels T solve le k) := by
  induction k with
  | zero => exact initial T _ solve le _ (by intro p x; simp [empty,Form.union_spec])
  | succ k ih => exact nextLevel T _ solve le _ ih

theorem correct (bin : Binary (system T)) (g : Fin q → Nat)
    (ok : Graded (grammar (system T) (fun _ _ => False)) g) (p : Fin q) (x : Vec d) :
    (levels T solve le (g p) p).atVec x ↔ Reach (system T) p x := by
  rw [levels_spec T solve le]
  constructor
  · exact Rank.sound (fun _ _ h => h.elim)
  · intro h
    obtain ⟨_,t⟩ := bounded_rank bin (fun _ _ => False) h
    exact bounded g ok t

theorem cofinal (p : Fin q) (f : Fork (system T) n p) :
    Height.cover solve T p (fun _ => 4*q*Height.loss T+1) = true ↔ Cofinal (system T) p := by
  rw [Height.cover_spec]
  exact ⟨fun ⟨_,r,h⟩ => f.threshold (Height.loss_bound T) (Walk.nil (n := 0)) r h,fun h => h _⟩

end AckermannBVASS.Strata
