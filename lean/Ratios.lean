import Classify

namespace AckermannBVASS.Eliminate
variable (A R : α → Int)

def Below (x y : α) := A y * R x ≤ A x * R y

theorem trans {x y z : α} (pos : 0 < A y) (left : 0 < A x) (right : 0 < A z)
    (h : Below A R x y) (g : Below A R y z) : Below A R x z := by
  apply Int.le_of_mul_le_mul_left _ pos
  rw [Int.mul_left_comm,Int.mul_left_comm (A y) (A x)]
  apply Int.le_trans (Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt right))
  rw [Int.mul_left_comm (A z)]
  exact Int.mul_le_mul_of_nonneg_left g (Int.le_of_lt left)

theorem maximum (L : List α) :
    (∀ i ∈ L, A i ≤ 0) ∨
    ∃ i ∈ L, 0 < A i ∧ ∀ j ∈ L, 0 < A j → Below A R j i := by
  induction L with
  | nil => exact .inl (by simp)
  | cons i L ih =>
    by_cases pos : 0 < A i
    · rcases ih with no | ⟨j,m,p,hi⟩
      · refine .inr ⟨i,List.mem_cons_self,pos,?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl | h
        · exact Int.le_refl _
        · have := no x h; omega
      by_cases g : Below A R i j
      · refine .inr ⟨j,List.mem_cons_of_mem _ m,p,?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl | h
        · exact g
        · exact hi _ h px
      · refine .inr ⟨i,List.mem_cons_self,pos,?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl | h
        · exact Int.le_refl _
        · apply trans A R p px pos (hi _ h px)
          unfold Below at *
          omega
    · rcases ih with no | ⟨j,m,p,hi⟩
      · left
        intro x hx
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · exact no _ h
      · refine .inr ⟨j,List.mem_cons_of_mem _ m,p,?_⟩
        intro x hx px
        rcases List.mem_cons.mp hx with rfl | h
        · omega
        · exact hi _ h px

theorem rational (L : List α)
    (zero : ∀ i ∈ L, A i = 0 → R i ≤ 0)
    (pair : ∀ i ∈ L, ∀ j ∈ L, 0 < A i → A j < 0 → A i * R j ≤ A j * R i) :
    ∃ a b : Int, 0 < b ∧ ∀ j ∈ L, b * R j ≤ A j * a := by
  rcases maximum A R L with no | ⟨i,m,pos,hi⟩
  · let B := (L.map (fun i => (R i).natAbs)).sum
    refine ⟨-(B : Int),1,by decide,?_⟩
    intro j hj
    rw [Int.one_mul,Int.mul_neg]
    by_cases h : A j = 0
    · simpa [h] using zero j hj h
    have lt : A j ≤ -1 := by have := no j hj; omega
    have mag : (R j).natAbs ≤ B := Siblings.summand (List.mem_map.mpr ⟨j,hj,rfl⟩)
    have neg := Int.mul_le_mul_of_nonneg_right lt (Int.natCast_nonneg B)
    rw [Int.neg_mul,Int.one_mul] at neg
    omega
  · refine ⟨R i,A i,pos,?_⟩
    intro j hj
    by_cases p : 0 < A j
    · exact hi j hj p
    by_cases z : A j = 0
    · rw [z,Int.zero_mul]
      exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt pos) (zero j hj z)
    exact pair i m j hj pos (by omega)

end AckermannBVASS.Eliminate
