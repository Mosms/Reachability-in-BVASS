import EquationBound
namespace AckermannBVASS.Small

def minimalBox (P : Vec n → Bool) (K : Nat) :=
  let A := (boxVectors K n).filter P
  A.filter fun x => A.all fun y =>
    decide ((∀ i, y i ≤ x i) → ∀ i, y i = x i)

theorem box_spec {P : Vec n → Prop} (p : Vec n → Bool) (spec : ∀ x, p x = true ↔ P x)
    (x : Vec n) : x ∈ minimalBox p K ↔ Minimal P x ∧ ∀ i, x i ≤ K := by
  simp only [minimalBox,List.mem_filter,boxVectors_correct,spec,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨le,h⟩,g⟩
    exact ⟨⟨h,fun y hy dom => funext (g y ⟨fun i => Nat.le_trans (dom i) (le i),hy⟩ dom)⟩,le⟩
  · rintro ⟨⟨h,min⟩,le⟩
    exact ⟨⟨le,h⟩,fun y hy dom => congrFun (min y hy.2 dom)⟩

def valid (E : EquationSystem n) (x : Vec n) := E.all (fun a => decide (a.value x = 0))

theorem valid_spec (E : EquationSystem n) (x : Vec n) : valid E x = true ↔ E.holds x := by
  simp [valid,List.all_eq_true,EquationSystem.holds]

def nonzero (E : EquationSystem n) (x : Vec n) :=
  valid E.cycles x && decide (¬ ∀ j, x j = 0)

theorem nonzero_spec (E : EquationSystem n) (x : Vec n) :
    nonzero E x = true ↔ E.cycles.holds x ∧ x ≠ zero n := by
  rw [nonzero,Bool.and_eq_true,valid_spec,decide_eq_true_eq]
  exact and_congr Iff.rfl (not_congr ⟨funext,congrFun⟩)

def present (E : EquationSystem n) : LinearPresentation n :=
  let P := minimalBox (nonzero E) (radius E)
  (minimalBox (valid E) (radius E)).map fun b => (b,P)

theorem present_spec (E : EquationSystem n) (x : Vec n) :
    (present E).holds x ↔ E.holds x := by
  have bases (y) : y ∈ minimalBox (valid E) (radius E) ↔ y ∈ E.bases := by
    rw [box_spec _ (valid_spec E),← E.bases_correct]
    exact ⟨And.left,fun m => ⟨m,(bounds E).1 y m⟩⟩
  let P := minimalBox (nonzero E) (radius E)
  have periods (y) : y ∈ P ↔ y ∈ E.periods := by
    unfold P
    rw [box_spec _ (nonzero_spec E),← E.periods_correct]
    exact ⟨And.left,fun m => ⟨m,(bounds E).2 y m⟩⟩
  rw [← EquationSystem.semilinear_correct]
  simp only [present,EquationSystem.semilinear,LinearPresentation.holds,List.mem_map,bases]
  have same (b : Vec n) : Linear b P x ↔ Linear b E.periods x := by
    constructor
    · rintro ⟨c,e⟩
      obtain ⟨l,m,g⟩ := monoidSum_to_list P c
      obtain ⟨u,h⟩ := monoidSum_from_list E.periods l (fun p hp => (periods p).mp (m p hp))
      exact ⟨u,by rw [h,g,e]⟩
    · rintro ⟨c,e⟩
      obtain ⟨l,m,g⟩ := monoidSum_to_list E.periods c
      obtain ⟨u,h⟩ := monoidSum_from_list P l (fun p hp => (periods p).mpr (m p hp))
      exact ⟨u,by rw [h,g,e]⟩
  constructor
  · rintro ⟨_,⟨b,m,rfl⟩,ok⟩
    exact ⟨_,⟨b,m,rfl⟩,(same b).mp ok⟩
  · rintro ⟨_,⟨b,m,rfl⟩,ok⟩
    exact ⟨_,⟨b,m,rfl⟩,(same b).mpr ok⟩
end AckermannBVASS.Small
