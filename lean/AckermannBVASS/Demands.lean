import AckermannBVASS.Model

namespace AckermannBVASS

/-- The positive part of the demand after the signed update in (13). -/
def updateDemand (demand : Vec d) (a : Effect d) : Vec d :=
  fun j => ((demand j : Int) - a j).toNat

inductive Pointwise (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pointwise R [] []
  | cons : R x y → Pointwise R xs ys → Pointwise R (x :: xs) (y :: ys)

theorem dominates_trans {x y z : Vec d} (xy : dominates x y) (yz : dominates y z) :
    dominates x z := fun j => Nat.le_trans (yz j) (xy j)

theorem sumList_cons (x : Vec d) (xs : List (Vec d)) :
    sumList (x :: xs) = add x (sumList xs) := by
  funext j
  simp [sumList, add]

/-- Choose a vector below each original value whose total is exactly the demand. -/
theorem split_sum (xs : List (Vec d)) (b : Vec d) (h : dominates (sumList xs) b) :
    ∃ bs : List (Vec d), Pointwise dominates xs bs ∧ sumList bs = b := by
  induction xs generalizing b with
  | nil =>
    refine ⟨[], .nil, ?_⟩
    funext j
    have hj := h j
    simp [sumList] at hj ⊢
    omega
  | cons x xs ih =>
    let c : Vec d := fun j => min (x j) (b j)
    let e : Vec d := fun j => b j - c j
    have he : dominates (sumList xs) e := by
      intro j
      have hj := h j
      rw [sumList_cons] at hj
      simp only [add] at hj
      change b j - min (x j) (b j) ≤ sumList xs j
      omega
    obtain ⟨cs,hcs,hs⟩ := ih e he
    refine ⟨c :: cs, .cons (fun j => Nat.min_le_left ..) hcs, ?_⟩
    rw [sumList_cons,hs]
    funext j
    simp [add,e,c]
    omega

theorem sumList_dominates {xs bs : List (Vec d)} (h : Pointwise dominates xs bs) :
    dominates (sumList xs) (sumList bs) := by
  induction h with
  | nil => intro j; exact Nat.le_refl _
  | cons h _ ih =>
    intro j
    rw [sumList_cons,sumList_cons]
    exact Nat.add_le_add (h j) (ih j)

theorem demanded_inputs_iff {a : Effect d} {z b y : Vec d} {xs : List (Vec d)}
    (applicable : equation a z xs y) :
    dominates y b ↔
      ∃ v : Vec d, ∃ bs : List (Vec d),
        dominates z v ∧ Pointwise dominates xs bs ∧ sumList (v :: bs) = updateDemand b a := by
  constructor
  · intro h
    have covers : dominates (sumList (z :: xs)) (updateDemand b a) := by
      intro j
      have hj := h j
      have eq := applicable j
      simp only [sumList_cons,add,updateDemand]
      omega
    obtain ⟨ws,r,he⟩ := split_sum (z :: xs) _ covers
    cases r with
    | cons hz hrs => exact ⟨_,_,hz,hrs,he⟩
  · rintro ⟨v,bs,hv,hs,eq⟩ j
    have h := sumList_dominates (.cons hv hs : Pointwise dominates (z::xs) (v::bs)) j
    rw [eq,sumList_cons] at h
    have hj := applicable j
    simp only [updateDemand,add] at h
    omega

/-- Replacing label and child values by any witnesses of their demands preserves the guard. -/
theorem realise_demand {a : Effect d} {z v b : Vec d} {xs bs : List (Vec d)}
    (label : dominates z v) (children : Pointwise dominates xs bs)
    (split : sumList (v :: bs) = updateDemand b a) :
    ∃ y : Vec d, equation a z xs y ∧ dominates y b := by
  let y : Vec d := fun j => (a j + (z j : Int) + (sumList xs j : Int)).toNat
  have h (j : Fin d) : (b j : Int) ≤ a j + (z j : Int) + (sumList xs j : Int) := by
    have h := sumList_dominates (.cons label children :
      Pointwise dominates (z::xs) (v::bs)) j
    rw [split,sumList_cons] at h
    simp only [updateDemand,add] at h
    omega
  refine ⟨y, ?_, ?_⟩
  · intro j
    have hj := h j
    change (y j : Int) = _
    dsimp [y]
    omega
  · intro j
    have hj := h j
    dsimp [y]
    omega

/-- A smaller reverse sibling and a smaller label give a larger reverse predecessor. -/
theorem reverse_dominated {a : Effect d} {parent child sibling label smallSibling smallLabel : Vec d}
    (guard : equation a label [child, sibling] parent)
    (hS : dominates sibling smallSibling) (hL : dominates label smallLabel) :
    ∃ w : Vec d, dominates w child ∧ equation a smallLabel [w, smallSibling] parent := by
  let w := add child (fun j => (sibling j - smallSibling j) + (label j - smallLabel j))
  refine ⟨w, (fun j => Nat.le_add_right ..), ?_⟩
  intro j
  have hj := guard j
  have hs := hS j
  have hl := hL j
  simp [w, sumList, add] at hj ⊢
  omega

/-- Validity of deriving a lower-dimensional call by reducing either coordinate count or rank. -/
def inductionIndex (d r : Nat) : Nat := d*(d+1)/2 + r

theorem inductionIndex_lower_rank (h : t < r) : inductionIndex d t < inductionIndex d r := by
  exact Nat.add_lt_add_left h _

theorem inductionIndex_remove (h : t ≤ d) : inductionIndex d t < inductionIndex (d+1) r := by
  have expansion : (d+1)*(d+1+1) = d*(d+1) + 2*(d+1) := by
    rw [Nat.mul_add, Nat.add_mul _ 1, Nat.one_mul, Nat.two_mul]
    omega
  unfold inductionIndex
  rw [expansion, Nat.add_mul_div_left _ _ (by decide : 0 < 2)]
  omega

end AckermannBVASS
