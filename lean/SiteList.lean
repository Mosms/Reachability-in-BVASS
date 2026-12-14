import SiteSupport

namespace AckermannBVASS.LabelWord
open Rank Batch Relations Rows Dimension

variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (p : Fin q)

theorem uncons {t : Letter D d q} {L : Word D d q} {z : Vec (width (t::L))}
    (h : (labels (t::L)).atVec z) :
    (label t).atVec (project (Fin.castAdd (width L)) z) ∧
    (labels L).atVec (project (Fin.natAdd d) z) := by
  obtain ⟨x,y,rfl⟩ := splitVec (show Vec (d+width L) from z)
  rw [show project (Fin.castAdd (width L)) (pack x y) = x from funext fun _ => pack_l ..,
    show project (Fin.natAdd d) (pack x y) = y from funext fun _ => pack_r ..]
  exact (cons ..).mp h

include C in
theorem sites {L : Word D d q} (sub : L ⊆ T) (c : TailColour (labels L).atVec) :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z →
      ∃ cs : List (Site (grammar (system T) Z) p), ∀ z, c.member z →
        ∀ vs, List.length vs = L.length → Matches cs (blocks L z vs) (updates L c.base) := by
  induction L with
  | nil =>
    refine ⟨0,fun _ _ _ _ => ⟨[],?_⟩⟩
    intro z hz vs len
    have nil := List.length_eq_zero_iff.mp len
    subst vs; exact .nil
  | cons t L ih =>
    let u := (c.project (Fin.castAdd (width L))).mono (Y := (label t).atVec)
      (by rintro _ ⟨x,h,rfl⟩; exact (uncons h).1)
    let v := (c.project (Fin.natAdd d)).mono (Y := (labels L).atVec)
      (by rintro _ ⟨x,h,rfl⟩; exact (uncons h).2)
    obtain ⟨K,hK⟩ := support C (sub List.mem_cons_self) u.toCombinationColour
    obtain ⟨B,hB⟩ := ih (List.cons_subset.mp sub).2 v
    refine ⟨max K B,?_⟩
    intro k le Z small
    obtain ⟨o⟩ := hK k (by omega) Z small p
    obtain ⟨cs,all⟩ := hB k (by omega) Z small
    let a : Site (grammar (system T) Z) p := ⟨_,u.toCombinationColour,o⟩
    refine ⟨a::cs,?_⟩
    intro z hz vs len
    cases vs with
    | nil => simp at len
    | cons w ws =>
      have ht : a.colour.member (project (Fin.castAdd (width L)) z) := ⟨z,hz,rfl⟩
      have hv : v.member (project (Fin.natAdd d) z) := ⟨z,hz,rfl⟩
      exact Matches.cons (a := t.1.update) (w := w) ht (all _ hv ws (by simpa using len))

include C in
theorem ports (L : List (Fin q)) :
    ∃ K, ∀ k ≥ K, ∀ Z, Covers T k Z →
      ∃ ps : List (PortVisit (edge (grammar (system T) Z) 0) p), ps.map PortVisit.state = L := by
  obtain ⟨K,h⟩ := routing C
  refine ⟨K,?_⟩
  intro k le Z small
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons i L ih =>
    obtain ⟨ps,rfl⟩ := ih
    obtain ⟨u,hu⟩ := h k le Z small p i
    obtain ⟨v,hv⟩ := h k le Z small i p
    exact ⟨⟨i,u,v,hu,hv⟩::ps,rfl⟩

end AckermannBVASS.LabelWord
