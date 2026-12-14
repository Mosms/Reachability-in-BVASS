import RaySets

namespace AckermannBVASS.Charts
open Eliminate

theorem add_eval (g : Effect d) (x y : Vec d) :
    dot g (intVec (add x y)) = dot g (intVec x) + dot g (intVec y) := by
  have e : intVec (add x y) = addEffect (intVec x) (intVec y) := by
    funext j; simp [intVec,add,addEffect]
  rw [e,swap,dot_add,swap _ g,swap (intVec y)]

theorem mul_eval (g : Effect d) (x : Vec d) (n : Nat) :
    dot g (intVec (nsmul n x)) = (n : Int) * dot g (intVec x) := by
  have e : intVec (nsmul n x) = fun i => (n : Int) * intVec x i := by
    funext j; simp [intVec,nsmul]
  rw [e,swap,dot_mul,swap (intVec x)]

variable {g : Effect d} {P : List (Vec d)} {a : Vec d}

theorem drift (ok : ∀ x, Linear a P x → 0 ≤ dot g (intVec x)) (c : Vec P.length) :
    0 ≤ dot g (intVec (monoidSum P c)) := by
  let n := (dot g (intVec a)).natAbs + 1
  have hi := ok _ ⟨fun i => n*c i,rfl⟩
  rw [monoidSum_mul,add_eval,mul_eval] at hi
  apply Int.le_of_not_gt
  intro lt
  have le := Int.mul_le_mul_of_nonneg_left
    (show dot g (intVec (monoidSum P c)) ≤ -1 by omega) (Int.natCast_nonneg n)
  rw [Int.mul_neg_one] at le
  unfold n at *
  omega

theorem constant (ok : ∀ x, Linear a P x → 0 ≤ dot g (intVec x))
    (low : ¬ 0 < dot g (intVec (periodSum P))) (hx : Linear a P x) :
    dot g (intVec x) = dot g (intVec a) := by
  obtain ⟨c,rfl⟩ := hx
  let n := (List.ofFn c).sum
  have le (i : Fin P.length) : c i ≤ n := Siblings.summand (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let u : Vec P.length := fun i => n - c i
  have eq : (fun i => c i + u i) = fun _ => n * (1 : Nat) := by
    funext i
    have := le i
    unfold u; omega
  have e := congrArg (monoidSum P) eq
  rw [monoidSum_add,monoidSum_mul] at e
  have f := congrArg (fun z => dot g (intVec z)) e
  change dot g (intVec (add _ _)) = dot g (intVec (nsmul n (periodSum P))) at f
  rw [add_eval,mul_eval] at f
  have l := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) (Int.le_of_not_gt low)
  have := drift ok c
  have := drift ok u
  rw [add_eval]
  omega

theorem latDiff {H : Fin m → Effect d} {u : Effect d}
    (h : Cosets.member id H u a) (e : Cosets.member id H u (add a y)) :
    IntegerEffectSpan H (intVec y) := by
  obtain ⟨v,hv,ev⟩ := h
  obtain ⟨w,hw,ew⟩ := e
  have eq : intVec y = addEffect w (negEffect v) := by
    funext j
    have h := congrFun ev j
    have l := congrFun ew j
    simp only [Tail.mask,id_eq,intVec,add,addEffect,negEffect,Int.natCast_add] at *
    omega
  rw [eq]
  exact hw.add hv.neg

end AckermannBVASS.Charts
