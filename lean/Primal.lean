import DualRows

namespace AckermannBVASS.Eliminate
open Directions

def positive (i : Fin m) : Row m where
  f x := x i
  rhs := 1
  sum _ _ := rfl
  mul _ _ := rfl

def image (H : Fin m → Effect d) (j : Fin d) (s b : Int) : Row m where
  f x := s * weightedEffect H x j
  rhs := b
  sum x y := by unfold addEffect; rw [weightedEffect_add,addEffect,Int.mul_add]
  mul k x := by rw [weightedEffect_scale,Int.mul_left_comm]

variable (sel : Fin n → Fin d) (H : Fin m → Effect d)

def rows (j : Fin d) :=
  if seen sel j then [image H j 1 0,image H j (-1) 0]
  else [image H j 1 1]

def system := (List.finRange m).map positive ++ (List.finRange d).flatMap (rows sel H)

theorem feasible (h : Feasible (system sel H)) : ∃ u, Valid sel H u := by
  obtain ⟨x,k,pos,ok⟩ := h
  have xp (i : Fin m) : 0 < x i := by
    have e := ok _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
    simp [positive] at e
    omega
  let u := fun i => (x i).toNat
  have eq : intVec u = x := funext fun i => Int.toNat_of_nonneg (Int.le_of_lt (xp i))
  refine ⟨u,fun i => by have := xp i; unfold u; omega,?_⟩
  intro j
  have localRow (r : Row m) (hr : r ∈ rows sel H j) :=
    ok r (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hr⟩))
  rw [eq]
  cases e : seen sel j with
  | true =>
    have l := localRow (image H j 1 0) (by simp [rows,e])
    have r := localRow (image H j (-1) 0) (by simp [rows,e])
    simp [image] at l r
    simp only [ite_true]
    omega
  | false =>
    have l := localRow (image H j 1 1) (by simp [rows,e])
    simp [image] at l
    simp only [Bool.false_eq_true,ite_false]
    omega

def balance (H : Fin m → Effect d) (r : Row m) (h : Effect d) (x : Effect m) :=
  r.f x + dot h (weightedEffect H x)

structure Cert (sel : Fin n → Fin d) (H : Fin m → Effect d) (w : Vec d)
    (r : Row m) (h : Effect d) : Prop where
  sign : ∀ j, seen sel j = false → h j ≤ 0
  cost : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ balance H r h x
  strict : r.rhs ≤ balance H r h (fun _ => 1) - dot h (intVec w)

variable {sel H}

theorem base {w : Vec d} (dir : Tail.Direction sel w) (mem : r ∈ system sel H) :
    ∃ h, Cert sel H w r h := by
  rcases List.mem_append.mp mem with u | u
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp u
    refine ⟨fun _ => 0,fun _ _ => Int.le_refl _,?_,?_⟩
    · intro x hx
      simpa [balance,positive,dot_zero] using hx i
    · simp [balance,positive,dot_zero]
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp u
  have pos (e : seen sel j = false) : 0 < w j := by
    apply Nat.pos_of_ne_zero
    intro z
    exact Bool.noConfusion (((seen_spec ..).mpr ((dir j).mp z)).symm.trans e)
  unfold rows at h
  split at h
  · rename_i e
    have z := (dir j).mpr ((seen_spec ..).mp e)
    rcases List.mem_cons.mp h with rfl | h
    · refine ⟨unitCoeff j (-1),?_,?_,?_⟩
      · intro i _; unfold unitCoeff; split <;> omega
      · intro x _; simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul]; omega
      · simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul,intVec,z]; omega
    · obtain rfl := List.mem_singleton.mp h
      refine ⟨unitCoeff j 1,?_,?_,?_⟩
      · intro i no
        have ne : i ≠ j := by intro he; subst i; exact Bool.noConfusion (e.symm.trans no)
        simp [unitCoeff,ne]
      · intro x _; simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul]; omega
      · simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul,intVec,z]; omega
  · rename_i e
    have high := pos (Bool.eq_false_iff.mpr e)
    obtain rfl := List.mem_singleton.mp h
    refine ⟨unitCoeff j (-1),?_,?_,?_⟩
    · intro i _; unfold unitCoeff; split <;> omega
    · intro x _; simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul]; omega
    · simp only [balance,image,dot_unit,Int.neg_mul,Int.one_mul,intVec]; omega

end AckermannBVASS.Eliminate
