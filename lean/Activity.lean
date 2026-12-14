import Deposit

namespace AckermannBVASS.Batch
open Rank

variable {G : Grammar Q d} {p : Q} {X : Vec d → Prop}

structure Occurrence (G : Grammar Q d) (p : Q) (C : CombinationColour X) where
  src : Q
  dst : Q
  fixed : Effect d
  before : List (Effect d)
  after : List (Effect d)
  enter : EffectWalk (edge G 0) p src before
  leave : EffectWalk (edge G 0) dst p after
  vary : ∀ y, X y → dominates y C.base → edge G 0 src dst (addEffect fixed (intVec y))

theorem collectMembers (C : CombinationColour X) (xs : List (Vec d))
    (ok : ∀ x ∈ xs, ∃ y, C.member y ∧ x = subtract y C.base) :
    ∃ ys : List (Vec d), ys.map (fun y => subtract y C.base) = xs ∧ ∀ y ∈ ys, C.member y := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨y,mem,rfl⟩ := ok x List.mem_cons_self
    obtain ⟨ys,eq,all⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx))
    refine ⟨y::ys,by simp [eq],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact mem
    · exact all a h

theorem slotSafe (a : Effect d) (x : Vec d) :
    prefixSafe (fun _ => (edgeMagnitude a : Int)) [addEffect a (intVec x)] := by
  have nonneg : ∀ j, 0 ≤ addEffect (fun _ => (edgeMagnitude a : Int)) (addEffect a (intVec x)) j := by
    intro j
    have := edge_abs_le a j
    have := Int.le_natAbs (a := -(a j))
    rw [Int.natAbs_neg] at this
    simp only [intVec,addEffect]
    omega
  exact (Trace.cons (fun _ => Int.natCast_nonneg _) (Trace.nil nonneg)).prefixSafe

def Occurrence.deposit {C : CombinationColour X} (o : Occurrence G p C) : Deposit G p where
  member x := ∃ y, C.member y ∧ x = subtract y C.base
  m := C.modulus
  pos := C.modulus_pos
  offset := wordEffect (o.before ++ addEffect o.fixed (intVec C.base) :: o.after)
  buffer := wordMagnitude o.before +
    (edgeMagnitude o.fixed + wordMagnitude o.after + edgeMagnitude o.fixed) +
    edgeMagnitude (wordEffect o.before)
  cycle xs pos div each := by
    obtain ⟨ys,rfl,mem⟩ := collectMembers C xs each
    rw [List.length_map] at pos div
    let u := sumList (ys.map (fun y => subtract y C.base))
    let v := add C.base u
    have ok : X v := C.combination ys mem pos div
    have dom : dominates v C.base := fun j => Nat.le_add_right ..
    let a := addEffect o.fixed (intVec v)
    refine ⟨o.before ++ a::o.after,o.enter.append (.cons (o.vary v ok dom) o.leave),?_,?_⟩
    · have left := (trace_from_wordMagnitude o.before (fun _ => (wordMagnitude o.before : Int))
        (fun _ => Int.le_refl _)).prefixSafe
      have right := (trace_from_wordMagnitude o.after (fun _ => (wordMagnitude o.after : Int))
        (fun _ => Int.le_refl _)).prefixSafe
      have guard : ∀ j, o.fixed j ≤ wordEffect [a] j := by
        intro j
        simp [a,wordEffect,addEffect,intVec]
        omega
      exact safe_append left (safe_append (slotSafe o.fixed v) right guard) (fun j => Int.le_refl _)
    · rw [wordEffect_append,wordEffect_append,wordEffect_cons,wordEffect_cons]
      funext j
      simp only [a,v,u,addEffect,intVec,add,Int.natCast_add]
      omega

theorem deposit_for_sites (L : List (Deposit G p)) (h : Nat) (rs : List (GroupRow d))
    (pos : 0 < rs.length) (div : (Deposit.all G p L).m ∣ rs.length)
    (each : ∀ r ∈ rs, (Deposit.all G p L).member r.excess) :
    ∃ w, EffectWalk (edge G h) p p w ∧
      prefixSafe (fun _ => ((Deposit.all G p L).buffer : Int)) w ∧
      wordEffect w = addEffect (Deposit.all G p L).offset (intVec (sumList (rs.map GroupRow.excess))) :=
  (Deposit.all G p L).forRows h rs pos div each

end AckermannBVASS.Batch
