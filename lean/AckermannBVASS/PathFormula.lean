import AckermannBVASS.Model

namespace AckermannBVASS

def affine (a : Effect d) (b : Int) (x : Vec d) : Int :=
  b + ((List.ofFn fun j : Fin d => a j * (x j : Int)).sum)

inductive Presburger : Nat → Type where
  | le : Effect n → Int → Presburger n
  | equal : Effect n → Int → Presburger n
  | congruent : Effect n → Int → Nat → Presburger n
  | and : Presburger n → Presburger n → Presburger n
  | or : Presburger n → Presburger n → Presburger n
  | not : Presburger n → Presburger n
  | existsNat : Presburger (n+1) → Presburger n

def Presburger.holds : Presburger n → Vec n → Prop
  | .le a b, x => affine a b x ≤ 0
  | .equal a b, x => affine a b x = 0
  | .congruent a b m, x => (m : Int) ∣ affine a b x
  | .and f g, x => f.holds x ∧ g.holds x
  | .or f g, x => f.holds x ∨ g.holds x
  | .not f, x => ¬ f.holds x
  | .existsNat f, x => ∃ y : Nat, f.holds (Fin.cases y x)

structure OrdinaryVASS (d : Nat) where
  states : Nat
  edges : List (Edge (Fin states) d)

def OrdinaryVASS.graph (V : OrdinaryVASS d) : Graph (Fin V.states) d :=
  V.edges.map fun e => (e, fun x => x = zero d)

structure PathTest (variables : Nat) where
  dimension : Nat
  vass : OrdinaryVASS dimension
  source : Fin vass.states
  target : Fin vass.states
  input : Fin dimension → Fin variables
  output : Fin dimension → Fin variables

def PathTest.holds (t : PathTest variables) (x : Vec variables) : Prop :=
  Path t.vass.graph t.source (fun j => x (t.input j)) t.target (fun j => x (t.output j))

structure Disjunct (d : Nat) where
  variables : Nat
  free : Fin d → Fin variables
  filter : Presburger variables
  tests : List (PathTest variables)

def Disjunct.holds (c : Disjunct d) (z : Vec d) : Prop :=
  ∃ x : Vec c.variables, (∀ j, z j = x (c.free j)) ∧
    c.filter.holds x ∧ ∀ t ∈ c.tests, t.holds x

abbrev PathFormula (d : Nat) := List (Disjunct d)

def PathFormula.holds (F : PathFormula d) (x : Vec d) : Prop := ∃ c ∈ F, c.holds x
def PathFormula.BoundedDimension (F : PathFormula d) (D : Nat) : Prop :=
  ∀ c ∈ F, ∀ t ∈ c.tests, t.dimension ≤ D

theorem PathFormula.append_holds (F G : PathFormula d) (x : Vec d) :
    (F ++ G : PathFormula d).holds x ↔ F.holds x ∨ G.holds x := by
  simp only [PathFormula.holds, List.mem_append]
  constructor
  · rintro ⟨c,h|h,hc⟩
    · exact Or.inl ⟨c,h,hc⟩
    · exact Or.inr ⟨c,h,hc⟩
  · rintro (⟨c,h,hc⟩ | ⟨c,h,hc⟩)
    · exact ⟨c,Or.inl h,hc⟩
    · exact ⟨c,Or.inr h,hc⟩

theorem PathFormula.append_bounded (F G : PathFormula d) (D : Nat) :
    (F ++ G : PathFormula d).BoundedDimension D ↔
      F.BoundedDimension D ∧ G.BoundedDimension D := by
  constructor
  · intro h
    exact ⟨fun c hc => h c (List.mem_append_left _ hc),
      fun c hc => h c (List.mem_append_right _ hc)⟩
  · rintro ⟨hF,hG⟩ c hc
    exact (List.mem_append.mp hc).elim (hF c) (hG c)

def subtract (x y : Vec d) : Vec d := fun j => x j - y j

structure CombinationColour (X : Vec d → Prop) where
  base : Vec d
  base_mem : X base
  modulus : Nat
  modulus_pos : 0 < modulus
  member : Vec d → Prop
  dominates_base : ∀ x, member x → dominates x base
  combination : ∀ xs : List (Vec d), (∀ x ∈ xs, member x) →
    0 < xs.length → modulus ∣ xs.length →
    X (add base (sumList (xs.map (fun x => subtract x base))))

def monoidSum (P : List (Vec d)) (c : Fin P.length → Nat) : Vec d :=
  fun j => (List.ofFn fun i : Fin P.length => c i * (P[i.val]'i.isLt) j).sum

def Linear (base : Vec d) (P : List (Vec d)) (x : Vec d) : Prop :=
  ∃ c, x = add base (monoidSum P c)

def PositiveDirection (P : List (Vec d)) (w : Vec d) : Prop :=
  ∃ c, (∀ i, 0 < c i) ∧ w = monoidSum P c

def project (sel : Fin k → Fin d) (x : Vec d) : Vec k := fun j => x (sel j)

private def liftIndices (sel : Fin k → Fin d) (P : List (Vec d)) :
    Fin (P.map (project sel)).length → Fin P.length :=
  fun i => ⟨i.val, by simpa using i.isLt⟩

theorem monoidSum_project (sel : Fin k → Fin d) (P : List (Vec d))
    (c : Fin P.length → Nat) :
    monoidSum (P.map (project sel)) (fun i => c (liftIndices sel P i)) =
      project sel (monoidSum P c) := by
  funext j
  simp only [monoidSum,project,liftIndices,List.getElem_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

/-- Lifting the projected chart preserves each period index, including duplicates and zero projections. -/
theorem linear_project_iff (sel : Fin k → Fin d) (b : Vec d) (P : List (Vec d)) (z : Vec k) :
    Linear (project sel b) (P.map (project sel)) z ↔
      ∃ x, Linear b P x ∧ project sel x = z := by
  constructor
  · rintro ⟨c,hc⟩
    let orig : Fin P.length → Nat := fun i => c ⟨i.val,by simp⟩
    have eq : (fun i => orig (liftIndices sel P i)) = c := by
      funext i
      rfl
    refine ⟨add b (monoidSum P orig),⟨orig,rfl⟩,?_⟩
    rw [hc,← eq,monoidSum_project]
    rfl
  · rintro ⟨x,⟨c,rfl⟩,rfl⟩
    refine ⟨fun i => c (liftIndices sel P i),?_⟩
    rw [monoidSum_project]
    rfl

theorem positiveDirection_project_iff (sel : Fin k → Fin d) (P : List (Vec d)) (z : Vec k) :
    PositiveDirection (P.map (project sel)) z ↔
      ∃ w, PositiveDirection P w ∧ project sel w = z := by
  constructor
  · rintro ⟨c,positive,hc⟩
    let orig : Fin P.length → Nat := fun i => c ⟨i.val,by simp⟩
    have eq : (fun i => orig (liftIndices sel P i)) = c := by
      funext i
      rfl
    refine ⟨monoidSum P orig,⟨orig,fun i => positive _,rfl⟩,?_⟩
    rw [hc,← eq,monoidSum_project]
  · rintro ⟨w,⟨c,positive,rfl⟩,rfl⟩
    refine ⟨fun i => c (liftIndices sel P i),fun i => positive _,?_⟩
    exact (monoidSum_project sel P c).symm

def nsmul (n : Nat) (x : Vec d) : Vec d := fun j => n * x j

structure TailColour (X : Vec d → Prop) extends CombinationColour X where
  periods : List (Vec d)
  in_linear : ∀ x, member x → Linear base periods x
  tail : ∀ x w, Linear base periods x → PositiveDirection periods w →
    ∃ N : Nat, ∀ n ≥ N, X (add x (nsmul n w))

def ColourCover (X : Vec d → Prop) (C : List (TailColour X)) : Prop :=
  ∀ x, X x → ∃ c ∈ C, c.member x

theorem colours_empty_iff {X : Vec d → Prop} {C : List (TailColour X)}
    (h : ColourCover X C) : C = [] ↔ ∀ x, ¬ X x := by
  constructor
  · rintro rfl x hx
    obtain ⟨c,hc,_⟩ := h x hx
    simp at hc
  · intro none
    cases C with
    | nil => rfl
    | cons c cs => exact False.elim (none c.base c.base_mem)

end AckermannBVASS
