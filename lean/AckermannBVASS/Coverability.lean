import AckermannBVASS.Demands

namespace AckermannBVASS

def CoverAt (G : Graph Q d) (b : Vec d) (p : Q) (x : Vec d) : Prop :=
  ∃ q y, Path G p x q y ∧ dominates y b

theorem CoverAt.upward {G : Graph Q d} {b x y : Vec d} (hc : CoverAt G b p x)
    (large : dominates y x) : CoverAt G b p y := by
  obtain ⟨q,z,h,hz⟩ := hc
  let extra := fun j : Fin d => y j - x j
  have heq : add x extra = y := by
    funext j
    have hj := large j
    simp [add,extra]
    omega
  refine ⟨q,add z extra,heq ▸ h.add_buffer extra, ?_⟩
  exact fun j => Nat.le_trans (hz j) (Nat.le_add_right _ _)

theorem CoverAt.step {G : Graph Q d} {b x y : Vec d} (h : step G p q x y)
    (hc : CoverAt G b q y) : CoverAt G b p x := by
  obtain ⟨r,z,hp,hz⟩ := hc
  exact ⟨r,z,.cons h hp,hz⟩

theorem cover_backward_closed {G : Graph Q d} {b x y : Vec d} (h : step G p q x y)
    (hc : ¬ CoverAt G b p x) : ¬ CoverAt G b q y := fun hy => hc (hy.step h)

/-- One ordinary VASS edge propagates an upward demand by subtracting its update. -/
theorem ordinary_predecessor {a : Effect d} {x b : Vec d} :
    (∃ y : Vec d, (∀ j, (y j : Int) = (x j : Int) + a j) ∧ dominates y b) ↔
      dominates x (updateDemand b a) := by
  constructor
  · rintro ⟨y,h,hd⟩ j
    have hj := hd j
    have he := h j
    simp [updateDemand]
    omega
  · intro h
    refine ⟨fun j => ((x j : Int) + a j).toNat, ?_, ?_⟩
    · intro j
      have hj := h j
      simp only [updateDemand] at hj
      dsimp
      omega
    · intro j
      have hj := h j
      simp only [updateDemand] at hj
      dsimp
      omega

def predecessorDemand (b x : Vec d) (a : Effect d) : Vec d :=
  fun j => ((b j : Int) - a j - (x j : Int)).toNat

/-- The labelled predecessor condition used to compute active leaf values. -/
theorem labelled_predecessor {a : Effect d} {x b : Vec d} {X : Vec d → Prop} :
    (∃ y z : Vec d, X z ∧ (∀ j, (y j : Int) = (x j : Int) + a j + (z j : Int)) ∧
      dominates y b) ↔ ∃ z, X z ∧ dominates z (predecessorDemand b x a) := by
  constructor
  · rintro ⟨y,z,hz,h,hd⟩
    refine ⟨z,hz,fun j => ?_⟩
    have hj := hd j
    have he := h j
    simp [predecessorDemand]
    omega
  · rintro ⟨z,hz,hd⟩
    refine ⟨fun j => ((x j : Int) + a j + (z j : Int)).toNat,z,hz,?_,?_⟩
    · intro j
      have hj := hd j
      simp only [predecessorDemand] at hj
      dsimp
      omega
    · intro j
      have hj := hd j
      simp only [predecessorDemand] at hj
      dsimp
      omega

theorem clip_predecessor (b x : Vec d) (a : Effect d) :
    let x' : Vec d := fun j => min (x j) (updateDemand b a j)
    dominates (updateDemand b a) x' ∧ dominates x x' ∧
      predecessorDemand b x' a = predecessorDemand b x a := by
  intro x'
  refine ⟨fun j => Nat.min_le_right ..,fun j => Nat.min_le_left ..,?_⟩
  funext j
  dsimp [x',predecessorDemand,updateDemand]
  omega

/-- The finite search box gives exactly the upward predecessor set. -/
theorem labelled_predecessor_box {a : Effect d} {x b : Vec d} {X : Vec d → Prop} :
    (∃ z, X z ∧ dominates z (predecessorDemand b x a)) ↔
    ∃ x' : Vec d, dominates (updateDemand b a) x' ∧ dominates x x' ∧
      ∃ z, X z ∧ dominates z (predecessorDemand b x' a) := by
  constructor
  · rintro ⟨z,hz,h⟩
    obtain ⟨left,right,eq⟩ := clip_predecessor b x a
    refine ⟨_,left,right,z,hz,?_⟩
    rw [eq]
    exact h
  · rintro ⟨u,_,xu,z,hz,hd⟩
    refine ⟨z,hz,fun j => ?_⟩
    have hj := hd j
    have hk := xu j
    simp only [predecessorDemand] at hj ⊢
    omega

end AckermannBVASS
