import Strata

namespace AckermannBVASS.Strata
open Rank Rows Pipeline

def respects (g : Vec q) (t : Transition (Fin q) d) : Bool :=
  match t.children with
  | [] => true
  | [p] => decide (g p ≤ g t.target)
  | [p,s] => decide (g p ≤ g t.target ∧ g s ≤ g t.target ∧
      (g p < g t.target ∨ g s < g t.target))
  | _ => false

def grading (T : Table D d q) : Option (Vec q) :=
  (boxVectors q q).find? fun g => T.all fun t => respects g t.1

theorem grading_ok (T : Table D d q) (h : grading T = some g) :
    Graded (grammar (system T) (fun _ _ => False)) g := by
  have all : (T.all fun t => respects g t.1) = true := by
    unfold grading at h
    exact (List.find?_some (p := fun g => T.all fun t => respects g t.1) h)
  have aux {ps r a} (e : rule (system T) ps r a) :
      ∃ b : Effect d, respects g (Transition.mk ps b r) = true := by
    obtain ⟨b,X,v,mem,_,_⟩ := e
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    exact ⟨b,(Prod.mk.inj eq).1 ▸ (show respects g t.1 = true from List.all_eq_true.mp all t ht)⟩
  constructor
  · intro p r a e
    obtain ⟨b,hb⟩ := aux e
    simpa [respects] using hb
  · intro p s r a e
    obtain ⟨b,hb⟩ := aux e
    simpa [respects] using hb

theorem grading_none (T : Table D d q) : grading T = none ↔
    ∀ g : Vec q, (∀ i, g i ≤ q) → ∃ t ∈ T, respects g t.1 = false := by
  rw [grading,List.find?_eq_none]
  simp only [boxVectors_correct,Bool.not_eq_true,List.all_eq_false]

def gradedSplit (T : Table D d q) (solve : Unary.Solver D d) (le : d ≤ D)
    (bin : Binary (system T)) (g : Vec q) (h : grading T = some g) : Split T where
  free p := levels T solve le (g p) p
  extra := []
  sound p x := (correct T solve le bin g (grading_ok T h) p x).mp
  cover := by
    intro k p x t no
    apply False.elim
    apply no
    apply (correct T solve le bin g (grading_ok T h) p x).mpr
    exact Rank.sound (fun s y => (correct T solve le bin g (grading_ok T h) s y).mp) t

abbrev Branching (D d : Nat) :=
  ∀ {q} (T : Table D d q), Binary (system T) → grading T = none → Split T

def algorithms (path : Scheme.Nonzero d) (branch : Branching d d) : Algorithms d where
  solve := Family.solver (Scheme.paths path)
  split := fun T bin =>
    match h : grading T with
    | some g => gradedSplit T (Family.solver (Scheme.paths path)) (Nat.le_refl _) bin g h
    | none => branch T bin h

end AckermannBVASS.Strata
