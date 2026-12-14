import SparseReturn
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}


theorem large_coordinate {C : Nat} {z c : Effect d} (h : parallel z c)
    (pos : 0 < c j) (upper : c j ≤ (C : Int)) (big : (C : Int)*C + C*C < z j)
    (lower : -(C : Int) ≤ z i) : 0 ≤ c i ∧ (c i ≠ 0 → (C : Int) + C ≤ z i) := by
  have sq := Int.mul_nonneg (Int.natCast_nonneg C) (Int.natCast_nonneg C)
  have e := h i j
  have nn : 0 ≤ c i := by
    apply Classical.byContradiction
    intro neg
    have one : c i ≤ -1 := by omega
    have x := Int.mul_le_mul_of_nonneg_left one (show 0 ≤ z j by
      have := Int.mul_nonneg (Int.natCast_nonneg C) (Int.natCast_nonneg C); omega)
    have y := Int.mul_le_mul_of_nonneg_right lower (Int.le_of_lt pos)
    have t := Int.mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg C)
    rw [Int.mul_neg_one] at x
    rw [Int.neg_mul] at y
    omega
  refine ⟨nn,fun ne => ?_⟩
  have cp : 1 ≤ c i := by omega
  have x := Int.mul_le_mul_of_nonneg_left cp (show 0 ≤ z j by
    have := Int.mul_nonneg (Int.natCast_nonneg C) (Int.natCast_nonneg C); omega)
  rw [Int.mul_one] at x
  have t := Int.mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg C)
  apply Classical.byContradiction
  intro neg
  have y := Int.mul_le_mul_of_nonneg_right (show z i ≤ (C : Int)+C by omega) (Int.le_of_lt pos)
  rw [Int.add_mul] at y
  omega

theorem parallel_gap {z v c : Effect d} (a : parallel z c) (b : parallel v c)
    (pos : 0 < c j) (eq : z j = v j + (n : Nat)*c j) (i : Fin d) :
    z i = v i + (n : Int)*c i := by
  have x := a i j
  rw [eq,Int.add_mul,b i j,Int.mul_assoc,Int.mul_comm (c j),← Int.mul_assoc,← Int.add_mul] at x
  exact Int.eq_of_mul_eq_mul_right (by omega : c j ≠ 0) x.symm



theorem cycle_insert {u : List (Effect d)} {z : Effect d}
    (s : AckermannBVASS.Trace z u (addEffect z (wordEffect u)))
    (pos : ∀ i, 0 ≤ wordEffect u i) (n : Nat) :
    AckermannBVASS.Trace z (copyWord u n) (addEffect z (scaleEffect n (wordEffect u))) := by
  induction n with
  | zero =>
    rw [show addEffect z (scaleEffect 0 (wordEffect u)) = z from
      funext fun i => by simp [addEffect,scaleEffect]]
    exact .nil s.start_nonneg
  | succ n ih =>
    rw [copyWord]
    have eq : addEffect z (scaleEffect (n+1) (wordEffect u)) =
        addEffect (addEffect z (scaleEffect n (wordEffect u))) (wordEffect u) := by
      funext i; simp [addEffect,scaleEffect,Int.add_mul,Int.add_assoc]
    rw [eq]
    exact s.append (ih.translate pos)

theorem close_sum (u : List (Effect d)) (a : Effect d) (i : Fin d) :
    wordEffect (u++[a]) i = wordEffect u i + a i := by
  rw [wordEffect_append]
  simp [wordEffect,addEffect]

end AckermannBVASS.Joint.Effective.Geometric
