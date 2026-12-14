import ClosedSets

namespace AckermannBVASS.Siblings
open Rows Trees Rank Reindex

structure BoxFormula (sel : Fin n → Fin d) (T : Table D d q) (L : Nat) where
  form : Sets D d q
  spec : ∀ p x, inside sel L x → ((form p).atVec x ↔ Reach (system T) p x)

inductive Case (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) (H : Fin m → Effect d) where
  | separated (get : ∀ L, BoxFormula sel T L)
  | interior (w : Vec d) (cone : Tail.Cone sel T b H w)

variable (solve : Unary.Solver D (d+1)) (low : Engine D d)
    (T : Table D (d+1) q) (bin : Binary (system T))
    (H : Fin m → Effect (d+1)) (a : Fin q → Effect (d+1)) (charge : Cosets.charges T H a)
    (b : Vec (d+1))

abbrev Cases := ∀ {n} (sel : Fin (n+1) → Fin (d+1)), Closed H sel →
  Case sel T (project sel b) H

variable (casesFor : Cases T H b)

def solveProjection : {n : Nat} → (sel : Fin n → Fin (d+1)) → Closed H sel →
    Output sel T (project sel b)
  | 0,sel,_ => empty solve sel T _
  | n+1,sel,closed => by
    let S := Cosets.charts sel H a
    let f := fun v (h : v ∈ periods S) =>
      solveProjection (fun i => sel ((zerosOf v).get i)) (child_closed closed h)
    let L := childrenFor (sel := sel) (b := project sel b) S f
    have ready : Ready sel T (project sel b) H a (past solve L) (inherited solve L) :=
      ⟨inherit_spec solve L,included_children (sel := sel) (b := project sel b) (T := T) S solve f,charge⟩
    cases casesFor sel closed with
    | separated get =>
      let A := get (bound solve sel T (project sel b) H a (inherited solve L))
      exact noDirection solve (saved solve L) ready A.form A.spec
    | interior w cone => exact interior solve low (0 : Fin (n+1)) (saved solve L) ready cone bin
termination_by n _ _ => n
decreasing_by exact zeros_lt _ (nonzero h)

def full : Output id T b := solveProjection solve low T bin H a charge b casesFor id (full_closed H)

def fullMinima := minimal (full solve low T bin H a charge b casesFor).marks

theorem full_spec (p : Fin q) (x : Vec (d+1)) :
    (p,x) ∈ fullMinima solve low T bin H a charge b casesFor ↔ Minimal (Reach (system T) p) x := by
  let A := full solve low T bin H a charge b casesFor
  have e : projection id T p = Reach (system T) p := by
    funext y
    apply propext
    constructor
    · rintro ⟨u,h,he⟩
      change u = y at he
      rwa [← he]
    · exact fun h => ⟨y,h,rfl⟩
  exact (A.minima p x).trans (by rw [e])

end AckermannBVASS.Siblings
