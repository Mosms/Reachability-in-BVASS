import AckermannBVASS.LinearColours

namespace AckermannBVASS

def combineAt (base : Vec d) (xs : List (Vec d)) : Vec d :=
  add base (sumList (xs.map (fun x => subtract x base)))

theorem combineAt_project (sel : Fin k → Fin d) (base : Vec d) (xs : List (Vec d)) :
    project sel (combineAt base xs) = combineAt (project sel base) (xs.map (project sel)) := by
  funext j
  simp [project,combineAt,add,sumList,subtract,List.map_map,Function.comp_def]

/-- One conjunct of a joint chart, with its local colour based at the shared anchor. -/
structure ProjectedBatch (base : Vec d) where
  coordinates : Nat
  select : Fin coordinates → Fin d
  accepts : Vec coordinates → Prop
  colour : CombinationColour accepts
  anchor : colour.base = project select base

variable {d : Nat} {base : Vec d}

def JointMember (tests : List (ProjectedBatch base)) (x : Vec d) : Prop :=
  ∀ b ∈ tests, b.colour.member (project b.select x)

def JointAccepts (tests : List (ProjectedBatch base)) (x : Vec d) : Prop :=
  ∀ b ∈ tests, b.accepts (project b.select x)

def jointModulus (tests : List (ProjectedBatch base)) : Nat :=
  (tests.map (fun b => b.colour.modulus)).foldr (· * ·) 1

theorem jointModulus_pos (tests : List (ProjectedBatch base)) : 0 < jointModulus tests := by
  induction tests with
  | nil => exact Nat.zero_lt_one
  | cons a tests ih => exact Nat.mul_pos a.colour.modulus_pos ih

theorem jointModulus_dvd_of_mem {tests : List (ProjectedBatch base)} {b : ProjectedBatch base}
    (mem : b ∈ tests) : b.colour.modulus ∣ jointModulus tests := by
  induction tests with
  | nil => cases mem
  | cons a tests ih =>
    change b.colour.modulus ∣ a.colour.modulus * jointModulus tests
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,rfl⟩
    · obtain ⟨q,eq⟩ := ih rest
      refine ⟨a.colour.modulus*q,?_⟩
      rw [eq]
      ac_rfl

theorem JointAccepts.anchor (tests : List (ProjectedBatch base)) : JointAccepts tests base := by
  intro b _
  rw [← b.anchor]
  exact b.colour.base_mem

/-- The common modulus preserves every path test at once after the shared
    anchor and the colours of the projected solutions have been obtained. -/
theorem joint_combination {tests : List (ProjectedBatch base)} {xs : List (Vec d)}
    (same : ∀ x ∈ xs, JointMember tests x) (nonempty : 0 < xs.length)
    (multiple : jointModulus tests ∣ xs.length) :
    JointAccepts tests (combineAt base xs) := by
  intro b hb
  rw [combineAt_project,← b.anchor]
  refine b.colour.combination _ ?_ ?_ ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact same x hx b hb
  · simpa using nonempty
  · rw [List.length_map]
    exact Nat.dvd_trans (jointModulus_dvd_of_mem hb) multiple

end AckermannBVASS
