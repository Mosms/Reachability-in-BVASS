import QESolver
import DeepRay

namespace AckermannBVASS.Charts
open Slack Relations

def proj (sel : Fin n → Fin d) (S : LinearPresentation d) : LinearPresentation n :=
  S.map fun c => (project sel c.1,c.2.map (project sel))

theorem proj_spec (sel : Fin n → Fin d) (S : LinearPresentation d) (x : Vec n) :
    (proj sel S).holds x ↔ imageAt sel S.holds x := by
  simp only [proj,LinearPresentation.holds,List.mem_map,imageAt]
  constructor
  · rintro ⟨_,⟨c,mem,rfl⟩,ok⟩
    obtain ⟨y,hy,eq⟩ := (linear_project_iff ..).mp ok
    exact ⟨y,⟨c,mem,hy⟩,eq⟩
  · rintro ⟨y,⟨c,mem,hy⟩,rfl⟩
    exact ⟨_,⟨c,mem,rfl⟩,(linear_project_iff ..).mpr ⟨y,hy,rfl⟩⟩

def conj (C : Conjunction n) := proj (Fin.castAdd (C.length+C.length)) (Small.present (equations C))

def arith (P : Presburger n) : LinearPresentation n :=
  (QuantifierFree.disjuncts true (QE.solve P)).flatMap conj

theorem correct (P : Presburger n) (x : Vec n) :
    (arith P).holds x ↔ P.holds x := by
  have e : ((QuantifierFree.disjuncts true (QE.solve P)).holds x) ↔ P.holds x := by
    simp only [QuantifierFree.disjuncts_correct,↓reduceIte,QE.solve_correct]
  rw [← e]
  constructor
  · rintro ⟨c,hc,hx⟩
    obtain ⟨C,mem,h⟩ := List.mem_flatMap.mp hc
    exact ⟨C,mem,(equations_spec ..).mpr ((proj_spec ..).mp ⟨c,h,hx⟩)⟩
  · rintro ⟨C,mem,h⟩
    obtain ⟨c,hc,hx⟩ := (proj_spec ..).mpr ((equations_spec ..).mp h)
    exact ⟨c,List.mem_flatMap.mpr ⟨C,mem,hc⟩,hx⟩

def minima (P : Presburger n) :=
  let B := (arith P).map Prod.fst
  B.filter fun x => B.all fun y => decide ((∀ i, y i ≤ x i) → ∀ i, y i = x i)

theorem base_in (P : Presburger n) (c : LinearChart n) (m : c ∈ arith P) : P.holds c.1 :=
  (correct P _).mp ⟨c,m,fun _ => 0,by rw [monoidSum_zero]; funext j; simp [add,zero]⟩

theorem minima_spec (P : Presburger n) (x : Vec n) : x ∈ minima P ↔ Minimal P.holds x := by
  simp only [minima,List.mem_filter,List.mem_map,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨L,m,rfl⟩,h⟩
    refine ⟨base_in P L m,?_⟩
    intro y e le
    obtain ⟨T,u,a,rfl⟩ := (correct P _).mpr e
    have b (j) : T.1 j ≤ L.1 j := Nat.le_trans (Nat.le_add_right ..) (le j)
    funext j
    have t := h T.1 ⟨T,u,rfl⟩ b j
    have z := le j
    unfold add at z ⊢; omega
  rintro ⟨h,min⟩
  obtain ⟨L,m,a,rfl⟩ := (correct P _).mpr h
  refine ⟨⟨L,m,min _ (base_in P _ m) (fun _ => Nat.le_add_right ..)⟩,?_⟩
  rintro _ ⟨T,u,rfl⟩ l i
  exact congrFun (min _ (base_in P _ u) l) i

theorem minima_length (P : Presburger n) : (minima P).length ≤ (arith P).length :=
  Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map _))
attribute [irreducible] minima
end AckermannBVASS.Charts
