import AckermannBVASS.Demands
import AckermannBVASS.PathFormula

namespace AckermannBVASS

private theorem sum_tabulate_add (f g : Fin n → Nat) :
    (List.ofFn fun i => f i + g i).sum = (List.ofFn f).sum + (List.ofFn g).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons]
    rw [ih]
    omega

private theorem sum_tabulate_mul (f : Fin n → Nat) (k : Nat) :
    (List.ofFn fun i => k*f i).sum = k*(List.ofFn f).sum := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ,List.sum_cons,ih,Nat.mul_add]

theorem monoidSum_add (P : List (Vec d)) (f g : Fin P.length → Nat) :
    monoidSum P (fun i => f i + g i) = add (monoidSum P f) (monoidSum P g) := by
  funext j
  simp only [monoidSum,add,Nat.add_mul]
  exact sum_tabulate_add _ _

theorem monoidSum_mul (P : List (Vec d)) (f : Fin P.length → Nat) (k : Nat) :
    monoidSum P (fun i => k * f i) = nsmul k (monoidSum P f) := by
  funext j
  simp only [monoidSum,nsmul,Nat.mul_assoc]
  exact sum_tabulate_mul _ _

theorem monoidSum_zero (P : List (Vec d)) :
    monoidSum P (fun _ => 0) = zero d := by
  have h := monoidSum_mul P (fun _ => 0) 0
  have hz : nsmul 0 (monoidSum P (fun _ => 0)) = zero d := by
    funext j
    simp [nsmul,zero]
  rw [hz] at h
  simpa using h

private theorem linear_excess_sum (b : Vec d) (P : List (Vec d)) (xs : List (Vec d))
    (inside : ∀ x ∈ xs, Linear b P x) :
    ∃ c, sumList (xs.map (fun x => subtract x b)) = monoidSum P c := by
  induction xs with
  | nil =>
    refine ⟨fun _ => 0,?_⟩
    rw [monoidSum_zero]
    rfl
  | cons x xs ih =>
    obtain ⟨f,hf⟩ := inside x (by simp)
    obtain ⟨g,hg⟩ := ih (fun y hy => inside y (by simp [hy]))
    have excess : subtract x b = monoidSum P f := by
      rw [hf]
      funext j
      simp [subtract,add]
    exact ⟨fun i => f i+g i, by simp [sumList_cons,excess,hg,monoidSum_add]⟩

/-- The no-path-test case of the numerical conclusion of Theorem 2.1. -/
def linearColour (b : Vec d) (P : List (Vec d)) (X : Vec d → Prop)
    (incl : ∀ x, Linear b P x → X x) : TailColour X where
  base := b
  base_mem := incl b ⟨fun _ => 0,by rw [monoidSum_zero]; funext j; simp [add,zero]⟩
  modulus := 1
  modulus_pos := by decide
  member := Linear b P
  dominates_base := by
    rintro _ ⟨f,rfl⟩ j
    exact Nat.le_add_right .. 
  combination := by
    intro xs member _ _
    obtain ⟨c,hc⟩ := linear_excess_sum b P xs member
    apply incl
    exact ⟨c,by rw [hc]⟩
  periods := P
  in_linear := fun _ h => h
  tail := by
    rintro x w ⟨f,rfl⟩ ⟨g,_,rfl⟩
    refine ⟨0,fun n _ => incl _ ?_⟩
    refine ⟨fun i => f i + n * g i,?_⟩
    rw [monoidSum_add,monoidSum_mul]
    funext j
    simp [add,Nat.add_assoc]

abbrev LinearPresentation (d : Nat) := List (Vec d × List (Vec d))
def LinearPresentation.holds (S : LinearPresentation d) (x : Vec d) : Prop :=
  ∃ c ∈ S, Linear c.1 c.2 x

def LinearPresentation.colours (S : LinearPresentation d) : List (TailColour S.holds) :=
  S.attach.map fun c => linearColour c.val.1 c.val.2 S.holds (fun _ h => ⟨c.val,c.property,h⟩)

theorem LinearPresentation.colours_cover (S : LinearPresentation d) :
    ColourCover S.holds S.colours := by
  intro x hx
  obtain ⟨c,hc,inside⟩ := hx
  let b : {c // c ∈ S} := ⟨c,hc⟩
  let color := linearColour c.1 c.2 S.holds (fun _ h => ⟨c,hc,h⟩)
  refine ⟨color, ?_,inside⟩
  exact List.mem_map.mpr ⟨b, by simp,rfl⟩

end AckermannBVASS
