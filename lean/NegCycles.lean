import Return

namespace AckermannBVASS.Tail
open Rows Siblings

variable {sel : Fin n → Fin d} {T : Table D d q} {w : Vec d} {H : Fin m → Effect d}

theorem negative (dir : Direction sel w) (tail : TailEffect (edge T) r H (intVec w))
    (pos : ∃ v, IntegerEffectSpan H v ∧ ∀ j, 0 < v (sel j)) :
    ∃ B : Nat, ∀ b : Vec n, (∀ j, B ≤ b j) → Negative sel T b r := by
  obtain ⟨a,lat,hi⟩ := pos
  obtain ⟨N,hN⟩ := tail _ lat.neg.to_signed
  obtain ⟨u,path,eq⟩ := hN N (Nat.le_refl _)
  refine ⟨wordMagnitude u,fun b le => ⟨u,path,?_,le⟩⟩
  intro j
  rw [sum_mask,eq]
  simpa [addEffect,negEffect,scaleEffect,intVec,(dir _).mpr ⟨j,rfl⟩] using hi j

theorem uniform {R : α → Nat → Prop} (L : List α)
    (h : ∀ a, ∃ B : Nat, ∀ k ≥ B, R a k) :
    ∃ B : Nat, ∀ k ≥ B, ∀ a ∈ L, R a k := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons a L ih =>
    obtain ⟨A,ha⟩ := h a
    obtain ⟨B,hb⟩ := ih
    refine ⟨max A B,?_⟩
    intro k le y mem
    rcases List.mem_cons.mp mem with rfl | m
    · exact ha k (by omega)
    · exact hb k (by omega) y m

theorem pumps (dir : Direction sel w) (tail : ∀ r, TailEffect (edge T) r H (intVec w))
    (pos : ∃ v, IntegerEffectSpan H v ∧ ∀ j, 0 < v (sel j)) :
    ∃ B : Nat, ∀ k ≥ B, ∀ r, Negative sel T (fun _ => k) r := by
  have each (r : Fin q) : ∃ B : Nat, ∀ k ≥ B, Negative sel T (fun _ => k) r := by
    obtain ⟨B,h⟩ := negative dir (tail r) pos
    exact ⟨B,fun k le => h _ (fun _ => le)⟩
  obtain ⟨B,h⟩ := uniform (List.finRange q) each
  exact ⟨B,fun k le r => h k le r (List.mem_finRange _)⟩

structure Cone (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n)
    (H : Fin m → Effect d) (w : Vec d) : Prop where
  dir : Direction sel w
  lattice : IntegerEffectSpan H (intVec w)
  walks : ∀ p, TailEffect (edge T) p H (intVec w)
  cycles : ∀ p u, EffectWalk (edge T) p p u → IntegerEffectSpan H (wordEffect u)
  conn : ∀ p r, ∃ u, EffectWalk (edge T) p r u
  neg : ∀ r, Negative sel T b r
  cofinal : ∀ p, Cofinal (system T) p

theorem Cone.data (C : Cone sel T b H w) (p : Fin q) : Data sel T b p H w :=
  ⟨C.dir,C.lattice,C.walks p,C.cycles p,return_of_negative (C.conn p) C.neg,C.cofinal p⟩

end AckermannBVASS.Tail
