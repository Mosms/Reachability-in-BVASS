import Separator

namespace AckermannBVASS.Eliminate

def functional (h : Effect d) : Row d where
  f := dot h
  rhs := 0
  sum x y := by rw [swap,dot_add,swap x,swap y]
  mul k x := by rw [swap,dot_mul,swap x]

def restrict (h : Effect d) (H : Fin m → Effect d) : Row m where
  f x := dot h (weightedEffect H x)
  rhs := 0
  sum x y := by
    unfold addEffect
    rw [weightedEffect_add]
    exact (functional h).sum _ _
  mul k x := by rw [weightedEffect_scale]; exact (functional h).mul _ _

theorem composition (H : Fin m → Effect d) (h : Effect d) (x : Effect m) :
    dot h (weightedEffect H x) = dot (fun i => dot h (H i)) x := by
  have e : dual (restrict h H) = fun i => dot h (H i) := by
    funext i
    simp [dual,restrict,weightedEffect_unit]
  exact (evaluate (restrict h H) x).trans (by rw [e])

theorem nonneg (h x : Effect d) (pos : ∀ i, 0 ≤ h i * x i) : 0 ≤ dot h x := by
  have aux (L : List Int) (ok : ∀ a ∈ L, 0 ≤ a) : 0 ≤ L.sum := by
    induction L with
    | nil => exact Int.le_refl _
    | cons a L ih =>
      rw [List.sum_cons]
      exact Int.add_nonneg (ok a List.mem_cons_self) (ih (fun i m => ok i (List.mem_cons_of_mem _ m)))
  apply aux
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  exact pos i

theorem column (H : Fin m → Effect d) (i : Fin m) :
    weightedEffect H (unitCoeff i 1) = H i := by
  rw [weightedEffect_unit]
  simp

theorem criterion (sel : Fin n → Fin d) (H : Fin m → Effect d) (h : Effect d) :
    Separator sel H h ↔
    (∀ j, Directions.seen sel j = false → h j ≤ 0) ∧
    (∀ i, 0 ≤ dot h (H i)) ∧ ¬ (∀ i, dot h (H i) = 0) := by
  constructor
  · intro s
    refine ⟨s.sign,fun i => ?_,?_⟩
    · rw [← column H i]
      exact s.cone _ (fun j => by unfold unitCoeff; split <;> decide)
    · intro zero
      obtain ⟨x,ne⟩ := s.proper
      apply ne
      rw [composition,show (fun i => dot h (H i)) = fun _ => 0 from funext zero,dot_zero]
  · rintro ⟨s,c,p⟩
    refine ⟨s,?_,?_⟩
    · intro x hx
      rw [composition]
      exact nonneg _ _ (fun i => Int.mul_nonneg (c i) (hx i))
    · apply Classical.byContradiction
      intro no
      apply p
      intro i
      exact Classical.byContradiction (fun e => no ⟨unitCoeff i 1,by rw [column]; exact e⟩)

end AckermannBVASS.Eliminate
