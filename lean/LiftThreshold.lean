import LinearTail
import SpineHeight

namespace AckermannBVASS.Tail
open Rows Siblings Inventory

variable {sel : Fin n → Fin d} {T : Table D d q} {b z : Vec n} {p : Fin q}
    {H : Fin m → Effect d} {w y : Vec d} {a : Effect d}
    {u : List (Effect d)} {x : Vec n}

def startAt (bank : CycleBank (short T h) p H (intVec w)) (a : Effect d)
    (y : Vec d) (M : Nat) :=
  bank.threshold (d*(edgeMagnitude a + norm y + M)) + (edgeMagnitude a + 2*M + bank.buffer)

theorem delta_size (a : Effect d) (y : Vec d) (u : List (Effect d)) :
    edgeMagnitude (addEffect (addEffect a (negEffect (intVec y))) (negEffect (wordEffect u))) ≤
      d*(edgeMagnitude a + norm y + wordMagnitude u) := by
  apply edge_upper
  intro j
  have := edge_abs_le a j
  have := norm_covers y j
  have := wordEffect_abs_le u j
  simp only [addEffect,negEffect,intVec]; omega

theorem short_positive (g : Data sel T b p H w) (charge : coset T p H a)
    (eq : mask sel a = intVec z) (bank : CycleBank (short T h) p H (intVec w))
    (run : Height.small (system T) h p y) (large : ∀ j, bank.buffer ≤ y j)
    (path : EffectWalk (short T h) p p u)
    (tr : Trace (intVec x) (u.map (mask sel)) (intVec z))
    (high : ∀ j, bank.buffer ≤ x j)
    (hk : startAt bank a y (wordMagnitude u) ≤ k) :
    ∃ t : Vec d, project sel t = z ∧ intVec t = shift a w k ∧
      norm t ≤ edgeMagnitude a + k * norm w ∧
      Short.Run (short T h) p p y t (bank.cost k + u.length) ∧
      Height.small (system T) (h + (bank.cost k + u.length)) p t := by
  have le : limit a u bank.buffer ≤ k := Nat.le_trans (Nat.le_add_left ..) hk
  obtain ⟨l,t,hi,proj,out,mid,tr'⟩ := lift g.dir eq tr high le
  let delta := addEffect (addEffect a (negEffect (intVec y))) (negEffect (wordEffect u))
  have ry : Reach (system T) p y := by
    obtain ⟨t,rt,vt,_⟩ := run
    exact ⟨t,rt,vt⟩
  have full : EffectWalk (edge T) p p u := by
    suffices ∀ {p r v}, EffectWalk (short T h) p r v → EffectWalk (edge T) p r v from this path
    intro p r v a
    induction a with
    | nil => exact .nil
    | cons e _ ih => exact .cons (actual e) ih
  have lat : IntegerEffectSpan H delta := (charge y ry).add (g.cycles u full).neg
  have go : Short.Run (short T h) p p y l (bank.cost k) := by
    apply bank.short_tail g.lattice.to_signed delta lat.to_signed (delta_size a y u)
      k (Nat.le_trans (Nat.le_add_right ..) hk) y l large hi
    rw [mid]
    funext j
    simp only [delta,shift,addEffect,negEffect]
    omega
  obtain ⟨v,len,pv,tv⟩ := go
  refine ⟨t,proj,out,?_,⟨v++u,by rw [List.length_append]; exact Nat.add_le_add_right len _,
    pv.append path,tv.append tr'⟩,?_⟩
  case refine_2 =>
    apply small_up (short_height (pv.append path) (tv.append tr') run (Nat.le_refl _))
    rw [List.length_append]; omega
  rw [norm,RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _)]
  apply RecordTree.maximum_le
  intro v m
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
  have e := congrFun out i
  have := edge_abs_le a i
  have := Nat.mul_le_mul_left k (norm_covers w i)
  simp only [intVec,shift,addEffect,scaleEffect,← Int.natCast_mul] at e
  omega

theorem start_affine (bank : CycleBank (short T h) p H (intVec w)) (a : Effect d)
    (y : Vec d) (M : Nat) :
    startAt bank a y M = startAt bank a y 0 +
      (Small.price H * (d*d) * bank.period + 2) * M := by
  unfold startAt CycleBank.threshold
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_zero,Nat.add_zero]
  simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

end AckermannBVASS.Tail
