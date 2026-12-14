import Threshold

namespace AckermannBVASS.Directions
open Siblings Rows Rank Reindex Tail Residue

abbrev Boundary (T : Table D d q) (H : Fin m → Effect d) :=
  ∀ {n} (sel : Fin (n+1) → Fin d), Closed H sel → (¬ ∃ u, Valid sel H u) →
    ∀ L, BoxFormula sel T L

variable {H : Fin m → Effect d} {T : Table D d q}
  (solve : Unary.Solver D d) (N : Network T H)
  (tour : Tour N) (pos : Pump.Positive H) (boundary : Boundary T H)

def demand : Vec d := fun _ => Pump.threshold solve N tour pos

def classify (sel : Fin (n+1) → Fin d) (closed : Closed H sel) :
    Case sel T (project sel (demand solve N tour pos)) H :=
  match e : choose sel H with
  | none => .separated (boundary sel closed (missing sel H e))
  | some u =>
    let h := chosen sel H e
    .interior (vector H u) (N.cone sel (direction h) ⟨_,cast h⟩
      (tail N tour h) (Pump.uniform_negative solve N tour pos h))

variable {H : Fin m → Effect (e+1)} {T : Table D (e+1) q}
  (solve : Unary.Solver D (e+1)) (low : Engine D e) (bin : Binary (system T))
  (active : ActiveLeaves T) (N : Network T H)
  (tour : Tour N) (pos : Pump.Positive H) (boundary : Boundary T H)

def siblings : Output id T (demand solve N tour pos) :=
  full solve low T bin H N.base (N.charges bin active) (demand solve N tour pos)
    (classify solve N tour pos boundary)

theorem minima (p : Fin q) (x : Vec (e+1)) :
    (p,x) ∈ minimal (siblings solve low bin active N tour pos boundary).marks ↔
    Minimal (Reach (system T) p) x := by
  rw [(siblings solve low bin active N tour pos boundary).minima]
  have eq : projection id T p = Reach (system T) p := by
    funext y
    apply propext
    constructor
    · rintro ⟨u,h,he⟩
      change u = y at he
      rwa [← he]
    · exact fun h => ⟨y,h,rfl⟩
  rw [eq]

theorem failure (p : Fin q) (x : Vec (e+1)) :
    ((siblings solve low bin active N tour pos boundary).failure p).atVec x ↔
    Reach (system T) p x ∧ ¬ Actual id T (demand solve N tour pos) p x :=
  (siblings solve low bin active N tour pos boundary).exactAt p x

end AckermannBVASS.Directions
