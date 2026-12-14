import SiblingSolver

namespace AckermannBVASS.Residue
open Rows Rank Tail

def side (T : Table D d q) (p : Fin q) :=
  ∃ s r a, rule (system T) [s,p] r a ∨ rule (system T) [p,s] r a

structure Network (T : Table D d q) (H : Fin m → Effect d) where
  origin : Fin q
  root : Vec d
  binary : side T origin
  run : Reach (system T) origin root
  paths : Fin q → List (Effect d)
  out : ∀ p, EffectWalk (edge T) origin p (paths p)
  back : ∀ p, ∃ u, EffectWalk (edge T) p origin u
  cycles : ∀ p u, EffectWalk (edge T) p p u → IntegerEffectSpan H (wordEffect u)
  cofinal : ∀ p, Cofinal (system T) p

variable {T : Table D d q} {H : Fin m → Effect d} (N : Network T H)

def diff (x y : Effect d) := addEffect x (negEffect y)

theorem minus (hx : IntegerEffectSpan H x) (hy : IntegerEffectSpan H y) :
    IntegerEffectSpan H (diff x y) := hx.add hy.neg

def Network.base (p : Fin q) := addEffect (intVec N.root) (wordEffect (N.paths p))

theorem Network.transport (e : edge T p r a) :
    IntegerEffectSpan H (diff (addEffect (N.base p) a) (N.base r)) := by
  obtain ⟨u,h⟩ := N.back r
  have l := N.cycles _ _ ((N.out p).append (.cons e h))
  have s := N.cycles _ _ ((N.out r).append h)
  rw [wordEffect_append,wordEffect_cons] at l
  rw [wordEffect_append] at s
  have eq : diff (addEffect (N.base p) a) (N.base r) =
      diff (addEffect (wordEffect (N.paths p)) (addEffect a (wordEffect u)))
        (addEffect (wordEffect (N.paths r)) (wordEffect u)) := by
    funext j
    simp only [Network.base,diff,addEffect,negEffect]
    omega
  rw [eq]
  exact minus l s

include N in
theorem Network.equal_side (s : side T p) (hx : Reach (system T) p x)
    (hy : Reach (system T) p y) :
    IntegerEffectSpan H (diff (intVec x) (intVec y)) := by
  obtain ⟨l,r,a,rule⟩ := s
  have f (z) (hz : Reach (system T) p z) : edge T l r (addEffect a (intVec z)) :=
    .inr ⟨p,a,z,rule,.start (.inl hz),rfl⟩
  have eq : diff (intVec x) (intVec y) =
      diff (diff (addEffect (N.base l) (addEffect a (intVec x))) (N.base r))
        (diff (addEffect (N.base l) (addEffect a (intVec y))) (N.base r)) := by
    funext j
    simp only [diff,addEffect,negEffect]
    omega
  rw [eq]
  exact minus (N.transport (f x hx)) (N.transport (f y hy))

theorem large {u : List (Effect d)} {x : Vec d} (hi : ∀ j, wordMagnitude u ≤ x j) :
    ∃ y, Trace (intVec x) u (intVec y) := by
  have tr := trace_from_wordMagnitude u (intVec x) (fun i => Int.ofNat_le.mpr (hi i))
  let y := addEffect (intVec x) (wordEffect u)
  have eq : intVec (fun i => (y i).toNat) = y :=
    funext fun i => Int.toNat_of_nonneg (tr.prefixSafe u [] (by simp) i)
  exact ⟨fun i => (y i).toNat,by rw [eq]; exact tr⟩

def active (T : Table D d q) (p : Fin q) (x : Vec d) :=
  ∃ r y, side T r ∧ Executes (edge T) p r x y

theorem Network.active_charge (hx : Reach (system T) p x) (act : active T p x) :
    IntegerEffectSpan H (diff (intVec x) (N.base p)) := by
  obtain ⟨r,y,s,u,walk,tr⟩ := act
  obtain ⟨v,hv⟩ := N.back p
  obtain ⟨z,hz,hi⟩ := N.cofinal p (fun _ => max (wordMagnitude u) (wordMagnitude v))
  obtain ⟨l,tl⟩ := large (u := u) (x := z) (fun j => Nat.le_trans (Nat.le_max_left ..) (hi j))
  obtain ⟨k,tk⟩ := large (u := v) (x := z) (fun j => Nat.le_trans (Nat.le_max_right ..) (hi j))
  have a := N.equal_side s (extend hx ⟨u,walk,tr⟩) (extend hz ⟨u,walk,tl⟩)
  have b := N.equal_side N.binary (extend hz ⟨v,hv,tk⟩) N.run
  have c := N.cycles _ _ ((N.out p).append hv)
  have eq : diff (intVec x) (N.base p) =
      diff (addEffect (diff (intVec y) (intVec l)) (diff (intVec k) (intVec N.root)))
        (wordEffect (N.paths p ++ v)) := by
    rw [tr.output,tl.output,tk.output,wordEffect_append]
    funext j
    simp only [Network.base,diff,addEffect,negEffect]
    omega
  rw [eq]
  exact minus (a.add b) c

end AckermannBVASS.Residue
