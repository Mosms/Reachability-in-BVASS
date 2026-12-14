import Faces
import Final

namespace AckermannBVASS.Dimension
open Rows Rank Trees Reindex Residue Restrict Directions Relations
open Marks

structure Supply (T : Table D d q) (p : Fin q) where
  count : Nat
  H : Fin count → Effect d
  gen : Generated T H
  tour : ∃ c, TourEffectTail (Tail.edge T) p H c

abbrev Generate (D : Nat) :=
  ∀ {d q}, d+1 ≤ D → Unary.Solver D (d+1) → (T : Table D (d+1) q) →
    Binary (system T) → Strong T → SideLeaves T → (∀ p, Cofinal (system T) p) →
    ∀ p, side T p → Supply T p

def pick (solve : Unary.Solver D d) (T : Table D d q) (has : ∃ p, side T p) :
    {p // side T p} := by
  let L := (List.finRange q).filter (Active.test solve T)
  have ne : L ≠ [] := by
    obtain ⟨p,h⟩ := has
    have mem : p ∈ L := List.mem_filter.mpr ⟨List.mem_finRange _,(Active.test_spec ..).mpr h⟩
    intro e; rw [e] at mem; contradiction
  exact ⟨L.head ne,(Active.test_spec ..).mp (List.mem_filter.mp (List.head_mem ne)).2⟩

variable {T : Table D d q} {H : Fin m → Effect d}
  (solve : Unary.Solver D d) (C : Core T r H) (lower : Lower D d r)
  (A : Siblings.Output id T b)

def free (L : List (Face H)) (k : Nat) (p : Fin q) :=
  (Batch.zone T k (boundaryForm solve C lower A L) p).atVec

theorem free_sound (L : List (Face H)) (k : Nat) (p : Fin q) (x : Vec d)
    (h : free solve C lower A L k p x) : Reach (system T) p x := by
  rcases (Batch.zone_spec ..).mp h with ⟨u,rt,vt,_⟩ | e
  · exact ⟨u,rt,vt⟩
  · exact ((boundary_spec ..).mp e).1

structure Records where
  faces : List (Face H)
  height : Nat
  entries : List (Entry (grammar (system T) (free solve C lower A faces height)))
  deep : ∀ k p x,
    AtMost (grammar (system T) (free solve C lower A faces height)) k p x →
    ¬ Height.small (system T) height p x → Siblings.Actual id T b p x →
    (∀ a ∈ faces, ¬ a.low x) → represented entries k p x

def catalogue (R : Records solve C lower A) : Catalogue T where
  H := R.height
  boundary := boundaryForm solve C lower A R.faces
  valid p x h := ((boundary_spec ..).mp h).1
  entries := R.entries
  covers k p x run high outside := by
    have reach := Rank.sound (free_sound solve C lower A R.faces R.height) run
    have no := fun e => outside ((boundary_spec ..).mpr ⟨reach,e⟩)
    exact R.deep k p x run high (Classical.byContradiction fun bad => no (.inl bad))
      (fun a mem low => no (.inr ⟨a,mem,low⟩))

abbrev Fill (D : Nat) :=
  ∀ {d q r m} {T : Table D (d+1) q} {H : Fin m → Effect (d+1)},
  d+1 ≤ D → (s : Unary.Solver D (d+1)) → (C : Core T r H) → (l : Lower D (d+1) r) →
  (A : Siblings.Output id T (demand s C.net C.tour (positive C.net))) → Records s C l A

def branches (gen : Generate D) (fill : Fill D) : Branches D := by
  intro d le solve low r q T bin strong leaves cof pair rank lower
  let p := pick solve T pair
  let G := gen le solve T bin strong leaves cof p.val p.property
  let N := network solve strong p.val p.property (cof p.val) G.gen
  let C : Core T r G.H := ⟨bin,leaves,rank,N,G.tour,G.gen⟩
  let A := siblingSets solve low rank N C.tour bin G.gen leaves (positive N) lower
  let R := fill le solve C lower A
  exact finish solve le T bin (Batch.split (Marks.interior (catalogue solve C lower A R)))

end AckermannBVASS.Dimension

namespace LinearBVASS
open AckermannBVASS

theorem record_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d)
    (gen : Dimension.Generate d) (fill : Dimension.Fill d)
    (sim : Simulation (Dimension.pipeline paths (Dimension.branches gen fill))) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  reachability_bound_of_implementation hd sim.implementation

end LinearBVASS
