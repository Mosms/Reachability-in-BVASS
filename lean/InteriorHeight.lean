import LiftWitness

namespace AckermannBVASS.Siblings
open Rows Rank Tail Trees Reindex

variable {sel : Fin n → Fin (d+1)} {T : Table D (d+1) q}
    {H : Fin m → Effect (d+1)} {a : Fin q → Effect (d+1)} {P : List (Prior D (d+1) q n)}
    {b : Vec n} {M : List (Mark q n)}
    (solve : Unary.Solver D (d+1)) (low : Engine D d) (j : Fin n)
    (saved : Saved sel T M) (r : Ready sel T b H a P M) (cone : Cone sel T b H w)
    (bin : Binary (system T))

theorem interior_form :
    let l := bound solve sel T b H a M
    let out := interior solve low j saved r cone bin
    let L := candidates q n l (fun v => Cosets.eligible sel H a v.1 v.2)
    out.marks = loop solve sel T b (q*(l+1)^n) L (restrictList sel out.entries) := by
  let g := interior_input solve r cone
  let l := bound solve sel T b H a M
  let S := saved.extend solve l (Store.sample sel T l (previous P))
    (fun p x _ v => Cut.sound (Store.sample_sound _ _ _ _ p x v) (fun t y s => (g.safe t y s).1))
  exact congrArg (loop solve sel T b (q*(l+1)^n)
    (candidates q n l (fun v => Cosets.eligible sel H a v.1 v.2))) S.spec.symm

theorem interior_height (tags : tableBound solve T R) :
    let l := bound solve sel T b H a M
    let out := interior solve low j saved r cone bin
    let L := candidates q n l (fun v => Cosets.eligible sel H a v.1 v.2)
    let B := mass solve sel T (L++restrictList sel out.entries)
    ∃ k, (∀ z ∈ L, ∃ g : LiftData sel (withLeaves T out.entries) b z k, g.factor R B ≤ k) ∧
    ∀ s ≥ k, 1 ≤ s → (∀ u ∈ out.entries, norm u.2 ≤ s) →
      BoundedLifts sel (withLeaves T out.entries) out.marks ((k+1)^(q*(l+1)^n)*(s+1)-1) := by
  intro l out L B
  obtain ⟨k,g⟩ := fixed_data cone r.charge R B l out.valid
  refine ⟨k,g,?_⟩
  intro s le pos init
  have eq : out.marks = loop solve sel T b (q*(l+1)^n) L (restrictList sel out.entries) :=
    interior_form solve low j saved r cone bin
  rw [eq]
  exact activation_height tags (Nat.le_refl B) g le pos init _
end AckermannBVASS.Siblings
