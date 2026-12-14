import TrivialFilter
import EffectivePaths
import Semantic
namespace AckermannBVASS.Joint.Effective

def rawFamily (P : Presburger n) (L : List (PathTest n)) : Family (Family.joint P L) :=
  (solve P (L.map liftTest)).rewriteTo (by simp [solution,tests,Family.joint,liftTest])

def reflexive (t : PathTest n) : Bool :=
  decide (t.source = t.target ∧ ∀ j, t.input j = t.output j)

theorem skip (P : Presburger n) (L : List (PathTest n)) (x : Vec n) :
    Family.joint P (L.filter fun t => !reflexive t) x ↔ Family.joint P L x := by
  refine ⟨fun h => ⟨h.1,?_⟩,fun h => ⟨h.1,fun t m => h.2 t (List.mem_filter.mp m).1⟩⟩
  intro t m
  by_cases e : reflexive t = true
  · obtain ⟨a,b⟩ := of_decide_eq_true e
    unfold PathTest.holds
    rw [a,funext b]
    exact .nil
  exact h.2 t (List.mem_filter.mpr ⟨m,by simp [e]⟩)

def family (P : Presburger n) (L : List (PathTest n)) : Family (Family.joint P L) := by
  refine Family.rewriteTo ?_ (skip P L)
  match L.filter (fun t => !reflexive t) with
  | [] => exact (simpleFilter P).rewriteTo (by simp [Family.joint])
  | t::ts => exact rawFamily P (t::ts)

def nonzero (D : Nat) : Scheme.Nonzero D := fun P L _ _ => family P L

def paths (D : Nat) : Family.Paths D := Scheme.paths (nonzero D)

def colours (F : PathFormula d) : Family F.holds :=
  Family.union F Disjunct.holds (fun c _ => by
    apply ((family c.filter c.tests).projectTo c.free).rewriteTo
    intro x
    constructor
    · rintro ⟨y,h,rfl⟩
      exact ⟨y,fun _ => rfl,h⟩
    · rintro ⟨y,eq,h⟩
      exact ⟨y,h,(funext eq).symm⟩)

def sat (F : PathFormula d) : Bool := !(colours F).colours.isEmpty

theorem sat_spec (F : PathFormula d) : sat F = true ↔ ∃ x, F.holds x := by
  rw [sat,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro h
    cases e : (colours F).colours with
    | nil => contradiction
    | cons c _ => exact ⟨_,c.base_mem⟩
  · rintro ⟨x,hx⟩ e
    exact (colours_empty_iff (colours F).covers).mp e x hx
end AckermannBVASS.Joint.Effective
