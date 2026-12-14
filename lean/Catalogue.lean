import Ports

namespace AckermannBVASS.Marks
open Rank Batch Trees Rows Relations

structure Entry (G : Grammar (Fin q) d) where
  target : Fin q
  base : Vec d
  direction : Vec d
  info : Record G target base direction
  certificate : Certificate info.data

variable {G : Grammar (Fin q) d}

def Entry.piece (e : Entry G) : Piece G :=
  ⟨e.target,e.base,e.direction,e.info.data,e.certificate⟩

def Entry.fits (e : Entry G) (p : Fin q) (y : Vec d) (u : Run q d) (L : List (Segment d)) :=
  e.target = p ∧ order u = e.info.ports.map PortVisit.state ∧
  dominates y (add e.base e.direction) ∧ ∃ fixed, Matches e.info.sites L fixed ∧
    (∀ j, wordEffect fixed j = (e.base j : Int) + (e.direction j : Int) + e.info.eta j) ∧
    wordMagnitude fixed ≤ e.info.A

theorem Entry.sound (e : Entry G) (shape : Layout (restricted G (h-1)) u L)
    (trace : Trace (blank d) (full L) (intVec y)) (fit : e.fits p y u L) :
    e.piece.state = p ∧ e.piece.data.member h y := by
  obtain ⟨target,ports,inside,fixed,labels,amount,bound⟩ := fit
  exact ⟨target,from_layout e.info shape trace ports labels amount bound inside⟩

def represented (C : List (Entry G)) (h : Nat) (p : Fin q) (x : Vec d) :=
  ∃ u L, Layout (restricted G (h-1)) u L ∧ Trace (blank d) (full L) (intVec x) ∧
    ∃ e ∈ C, e.fits p x u L

theorem match_pruned {T : Table D d q} {Z : Fin q → Vec d → Prop}
    (C : List (Entry (grammar (system T) Z))) (run : AtMost (grammar (system T) Z) h p x)
    (matchesAll : ∀ u L, u.root.1 = tag p true → u.Valid (annotated (system T) Z) →
      u.height ≤ cutoff d (q+q) (Height.loss T) (norm (zero d)) →
      Layout (restricted (grammar (system T) Z) (h-1)) u L →
      Trace (blank d) (full L) (intVec x) → ∃ e ∈ C, e.fits p x u L) :
    represented C h p x := by
  obtain ⟨u,L,rt,hv,ht,shape,tr⟩ := pruned run (show h ≤ h-1+1 by omega)
    (by unfold Height.loss; omega) (Height.loss_bound T)
  exact ⟨u,L,shape,tr,matchesAll u L rt hv ht shape tr⟩

structure Catalogue (T : Table D d q) where
  H : Nat
  boundary : Sets D d q
  valid : ∀ p x, (boundary p).atVec x → Reach (system T) p x
  entries : List (Entry (grammar (system T) (fun p => (zone T H boundary p).atVec)))
  covers : ∀ h p x, AtMost (grammar (system T) (fun p => (zone T H boundary p).atVec)) h p x →
    ¬ Height.small (system T) H p x → ¬ (boundary p).atVec x → represented entries h p x

def interior {T : Table D d q} (C : Catalogue T) : Interior T where
  H := C.H
  boundary := C.boundary
  valid := C.valid
  pieces := C.entries.map Entry.piece
  assign h p x t high outside := by
    obtain ⟨u,L,shape,tr,e,he,fit⟩ := C.covers h p x t high outside
    exact ⟨e.piece,List.mem_map.mpr ⟨e,he,rfl⟩,e.sound shape tr fit⟩

abbrev Construct (D : Nat) :=
  ∀ {d q}, d+1 ≤ D → (T : Table D (d+1) q) → (p : Fin q) →
    Binary (system T) → Component.Connected T p → Nonempty (Fork (system T) (q-1) p) →
    Cofinal (system T) p → Catalogue T

def build (make : Construct D) : Build D :=
  fun le T p bin conn fork cof => interior (make le T p bin conn fork cof)

end AckermannBVASS.Marks
