import Residue

namespace AckermannBVASS.Residue
open Rows Rank Tail

variable {T : Table D d q} {H : Fin m → Effect d} (N : Network T H)

def ActiveLeaves (T : Table D d q) :=
  ∀ p x, (Siblings.roots T).base p x → active T p x

theorem Network.step (e : edge T p r a)
    (lat : IntegerEffectSpan H (diff (intVec x) (N.base p)))
    (eq : ∀ j, (z j : Int) = (x j : Int) + a j) :
    IntegerEffectSpan H (diff (intVec z) (N.base r)) := by
  have same : diff (intVec z) (N.base r) =
      addEffect (diff (intVec x) (N.base p)) (diff (addEffect (N.base p) a) (N.base r)) := by
    funext j
    have := eq j
    simp only [diff,intVec,addEffect,negEffect]
    omega
  rw [same]
  exact lat.add (N.transport e)

theorem Network.charges (bin : Binary (system T)) (leaves : ActiveLeaves T) :
    Cosets.charges T H N.base := by
  intro p x h
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) h
  clear h
  change IntegerEffectSpan H (diff (intVec x) (N.base p))
  induction t with
  | start e =>
    exact N.active_charge (Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim) (.start e))
      (leaves _ _ e)
  | up _ ih => exact ih
  | one e _ eq ih => exact N.step (.inl e) ih eq
  | two e _ s eq l _ =>
    have run := Rank.sound (fun _ _ h => h.elim) s
    refine N.step (.inr ⟨_,_,_,e,.start (.inl run),rfl⟩) l ?_
    intro j
    have := eq j
    simp only [addEffect,intVec]
    omega

include N in
theorem Network.cone (sel : Fin n → Fin d) (dir : Direction sel w)
    (lat : IntegerEffectSpan H (intVec w)) (tail : ∀ p, TailEffect (edge T) p H (intVec w))
    (neg : ∀ p, Negative sel T b p) : Cone sel T b H w := by
  refine ⟨dir,lat,tail,N.cycles,?_,neg,N.cofinal⟩
  intro p r
  obtain ⟨u,back⟩ := N.back p
  exact ⟨_,back.append (N.out r)⟩

end AckermannBVASS.Residue
