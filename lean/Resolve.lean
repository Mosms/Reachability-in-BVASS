import Delete

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations Reindex

variable (solve : Unary.Solver D (d+1)) (sel : Fin n → Fin (d+1)) (T : Table D (d+1) q)
    (b : Vec n) (H : Nat) (E : Sets D (d+1) q) (eligible clear : Fin q → Vec n → Bool)
    (M : List (Mark q n)) (low : Engine D d) (j : Fin n)

def resolve :=
  let f := filterAt solve sel T b H E eligible clear M
  answer H f E (reduce H f sel T E low j).form

variable {solve sel T b H E eligible clear M}

theorem resolve_spec (g : Geometry solve sel T b H E eligible clear M) (bin : Binary (system T))
    (p : Fin q) (x : Vec (d+1)) :
    (resolve solve sel T b H E eligible clear M low j p).atVec x ↔
    Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x) := by
  let f := filterAt solve sel T b H E eligible clear M
  let R := reduce H f sel T E low j
  exact (stage g bin).2.2.2.2.2 R.form R.spec p x

end AckermannBVASS.Store
