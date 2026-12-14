import StoreRank
namespace AckermannBVASS.Siblings
open Rows Rank Trees Reindex
def rankedInterior {sel : Fin n → Fin (e+1)} {T : Table D (e+1) q}
    {H : Fin m → Effect (e+1)} {a : Fin q → Effect (e+1)} {P : List (Prior D (e+1) q n)}
    (solve : Unary.Solver D (e+1)) (strong : Dimension.Strong T) {o : Fin q}
    (side : Residue.side T o) (cof : Cofinal (system T) o)
    (rank : Dimension.Bound T (k+1)) (lower : Dimension.Lower D (e+1) k) (j : Fin n)
    (saved : Saved sel T M) (r : Ready sel T b H a P M) (cone : Tail.Cone sel T b H w)
    (bin : Binary (system T)) : Output sel T b :=
  let g := interior_input solve r cone
  let h := Store.stage g bin
  let l := bound solve sel T b H a M
  let L := saved.extend solve l (Store.sample sel T l (previous P))
    (fun p x _ v => Cut.sound (Store.sample_sound _ _ _ _ p x v) (fun r y s => (g.safe r y s).1))
  let test := Store.filterAt solve sel T b l (previous P) (Cosets.eligible sel H a) (clearAt P) M
  have drop : Dimension.Bound (Store.compiled l test sel T (previous P)) k :=
    (Dimension.stored sel j strong side cof (Store.allowed q n l test)
      (fun p x e => (g.safe p x e).1) rank).2
  let A := lower _ (Store.binary _ _ _ _) drop
  ⟨_,_,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.2 A.form A.spec,L.entries,L.valid,by
    intro z m e
    apply actual_of_success h.2.1
    apply (loop_origin solve b _ _ _ z m).resolve_left
    rw [← show restrictList sel L.entries = Store.initial sel T l (previous P) solve M from L.spec]
    exact cache_miss e⟩

variable (solve : Unary.Solver D (d+1)) 
    (T : Table D (d+1) q) (bin : Binary (system T))
    (strong : Dimension.Strong T) {o : Fin q}
    (side : Residue.side T o) (cof : Cofinal (system T) o)
    (rank : Dimension.Bound T (k+1)) (lower : Dimension.Lower D (d+1) k)
    (H : Fin m → Effect (d+1)) (a : Fin q → Effect (d+1)) (charge : Cosets.charges T H a)
    (b : Vec (d+1))

variable (casesFor : Cases T H b)

def rankedProjection : {n : Nat} → (sel : Fin n → Fin (d+1)) → Closed H sel →
    Output sel T (project sel b)
  | 0,sel,_ => empty solve sel T _
  | n+1,sel,closed => by
    let S := Cosets.charts sel H a
    let f := fun v (h : v ∈ periods S) =>
      rankedProjection (fun i => sel ((zerosOf v).get i)) (child_closed closed h)
    let L := childrenFor (sel := sel) (b := project sel b) S f
    have ready : Ready sel T (project sel b) H a (past solve L) (inherited solve L) :=
      ⟨inherit_spec solve L,included_children (sel := sel) (b := project sel b) (T := T) S solve f,charge⟩
    cases casesFor sel closed with
    | separated get =>
      let A := get (bound solve sel T (project sel b) H a (inherited solve L))
      exact noDirection solve (saved solve L) ready A.form A.spec
    | interior w cone => exact rankedInterior solve strong side cof rank lower (0 : Fin (n+1)) (saved solve L) ready cone bin
termination_by n _ _ => n
decreasing_by exact zeros_lt _ (nonzero h)


end AckermannBVASS.Siblings
