import RankDrop

namespace AckermannBVASS.Dimension
open Rows Rank Reindex Residue Directions Restrict

abbrev Lower (D d r : Nat) :=
  ∀ {q} (T : Table D d q), Binary (system T) → Bound T r → Full T

def Generated (T : Table D d q) (H : Fin m → Effect d) :=
  ∀ p w, EffectWalk (Tail.edge T) p p w →
    ∃ x, (∀ i, 0 ≤ x i) ∧ weightedEffect H x = wordEffect w

variable {T : Table D d q} {H : Fin m → Effect d}

theorem conservative (gen : Generated T H) (sep : Eliminate.Separator sel H h) :
    Conservative T h := by
  intro p w path
  obtain ⟨x,nonneg,eq⟩ := gen p w path
  rw [← eq]; exact sep.cone x nonneg

def restricted (solve : Unary.Solver D d) (rank : Bound T (r+1))
    (N : Network T H) (tour : Tour N) (bin : Binary (system T))
    (gen : Generated T H) (side : SideLeaves T) (lower : Lower D d r)
    (sep : Eliminate.Separator sel H h) (U : Nat) :
    {F : Trees.Sets D d q // ∀ p x, Eliminate.dot h (intVec x) ≤ (U : Int) →
      ((F p).atVec x ↔ Reach (system T) p x)} := by
  let routes := routing solve N
  let B := rangeBound routes solve h U
  let A := lower (restrictTable T h B) (binary _ _ h T)
    (drop N tour sep rank (state q B) (value q B)).2
  exact ⟨merge B A.form,merge_spec routes solve h U (conservative gen sep) side bin A⟩

def boundary (solve : Unary.Solver D d) (rank : Bound T (r+1)) (N : Network T H)
    (tour : Tour N) (bin : Binary (system T)) (gen : Generated T H) (side : SideLeaves T)
    (lower : Lower D d r) : Boundary T H := by
  intro n sel closed no L
  let h := Eliminate.find sel H closed no
  let A := restricted solve rank N tour bin gen side lower h.property (ceiling h.val L)
  exact ⟨A.val,fun p x le => A.property p x (upper h.property le)⟩

def siblingSets {T : Table D (e+1) q} {H : Fin m → Effect (e+1)}
    (solve : Unary.Solver D (e+1)) (low : Engine D e) (rank : Bound T (r+1))
    (N : Network T H) (tour : Tour N) (bin : Binary (system T)) (gen : Generated T H)
    (side : SideLeaves T) (pos : Pump.Positive H) (lower : Lower D (e+1) r) :
    Siblings.Output id T (demand solve N tour pos) :=
  siblings solve low bin
    (fun p x e => ⟨p,x,side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
    N tour pos (boundary solve rank N tour bin gen side lower)

end AckermannBVASS.Dimension
