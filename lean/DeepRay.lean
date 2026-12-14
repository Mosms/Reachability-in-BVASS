import StrictCone

namespace AckermannBVASS.Dimension
open Eliminate Directions Siblings Rows Rank Residue

variable {T : Table D d q} {H : Fin m → Effect d} (C : Core T r H)
  (solve : Unary.Solver D d) {a s : Vec d} {p : Fin q}

theorem directionCone (h : Strict H (intVec s)) :
    Tail.Cone (zerosOf s).get T
      (project (zerosOf s).get (demand solve C.net C.tour (positive C.net))) H s := by
  obtain ⟨k,hk,u,pos,eq⟩ := h.weights
  have valid : Valid (zerosOf s).get H u := by
    refine ⟨pos,fun j => ?_⟩
    simp only [eq,seen_spec,← zeros_spec]
    split
    · rename_i e; simp [scaleEffect,intVec,e]
    · rename_i e
      exact Int.mul_pos (Int.ofNat_lt.mpr hk) (Int.ofNat_lt.mpr (Nat.pos_of_ne_zero e))
  exact C.net.cone _ (zeros_spec s) h.1 (h.tail C.net C.tour)
    (Pump.uniform_negative solve C.net C.tour (positive C.net) valid)

include C in
theorem charge (ha : Reach (system T) p a) : Tail.coset T p H (intVec a) := by
  have ok := C.net.charges C.bin
    (fun p x e => ⟨p,x,C.side p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
  intro y hy
  have eq : addEffect (intVec a) (negEffect (intVec y)) =
      addEffect (diff (intVec a) (C.net.base p)) (negEffect (diff (intVec y) (C.net.base p))) := by
    funext j
    simp only [diff,addEffect,negEffect]
    omega
  rw [eq]
  exact (ok p a ha).add (ok p y hy).neg

theorem deepAnchor (hs : Strict H (intVec s)) (ha : Reach (system T) p a)
    (hit : Actual id T (demand solve C.net C.tour (positive C.net)) p a) :
    ∃ K, ∀ k ≥ K, ∀ Z : Fin q → Vec d → Prop, (∀ r x, Height.small (system T) k r x → Z r x) →
      (∀ r x, Z r x → Reach (system T) r x) → AtMost (grammar (system T) Z) 0 p a ∧
      Batch.Anchor (grammar (system T) Z) p a s := by
  obtain ⟨K,hK⟩ := Inventory.anchor (directionCone C solve hs) (positive C.net)
    (charge C ha) (actual_project (zerosOf s).get hit)
  obtain ⟨t,rt,vt⟩ := ha
  exact ⟨max K t.height,fun k hk Z small sound =>
    ⟨.start (.inl (small p a ⟨t,rt,vt,by omega⟩)),hK k (by omega) Z small sound⟩⟩

end AckermannBVASS.Dimension
