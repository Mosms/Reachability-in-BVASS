import QESolver
import Slack

namespace AckermannBVASS
open Relations Slack

structure Family (X : Vec d → Prop) where
  colours : List (TailColour X)
  covers : ColourCover X colours

namespace Family

variable {X Y : Vec d → Prop}

def rewriteTo (A : Family X) (eq : ∀ x, X x ↔ Y x) : Family Y where
  colours := A.colours.map (fun c => c.mono (fun x => (eq x).mp))
  covers := by
    intro x hx
    obtain ⟨c,h,ok⟩ := A.covers x ((eq x).mpr hx)
    exact ⟨_,List.mem_map.mpr ⟨c,h,rfl⟩,ok⟩

def projectTo (A : Family X) (sel : Fin k → Fin d) : Family (imageAt sel X) :=
  ⟨_,A.covers.project sel⟩

def union (L : List α) (f : α → Vec d → Prop) (A : ∀ i ∈ L, Family (f i)) :
    Family (fun x => ∃ i ∈ L, f i x) where
  colours := L.attach.flatMap (fun i => (A i.val i.property).colours.map
    (fun c => c.mono (fun _ h => ⟨i.val,i.property,h⟩)))
  covers := by
    rintro x ⟨i,h,ok⟩
    obtain ⟨c,hc,hx⟩ := (A i h).covers x ok
    exact ⟨_,List.mem_flatMap.mpr ⟨⟨i,h⟩,List.mem_attach ..,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,hx⟩

def conjunction (C : Conjunction n) : Family C.holds :=
  let S := (Small.present (equations C))
  let A : Family S.holds := ⟨S.colours,S.colours_cover⟩
  (A.projectTo (Fin.castAdd (C.length+C.length))).rewriteTo (fun x => (equations_spec C x).symm)

def arithmetic (P : Presburger n) : Family P.holds :=
  (union (QuantifierFree.disjuncts true (QE.solve P)) Conjunction.holds
    (fun C _ => conjunction C)).rewriteTo (fun x => by
      change (QuantifierFree.disjuncts true (QE.solve P)).holds x ↔ _
      simp only [QuantifierFree.disjuncts_correct,↓reduceIte,QE.solve_correct])

def joint (P : Presburger n) (L : List (PathTest n)) (x : Vec n) :=
  P.holds x ∧ ∀ t ∈ L, t.holds x

abbrev Paths (D : Nat) := ∀ {n : Nat} (P : Presburger n) (L : List (PathTest n)),
  L ≠ [] → (∀ t ∈ L, t.dimension ≤ D) → Family (joint P L)

def disjunct (solve : Paths D) (c : Disjunct d) (le : ∀ t ∈ c.tests, t.dimension ≤ D) :
    Family c.holds := by
  have A : Family (joint c.filter c.tests) := by
    match h : c.tests with
    | [] => exact (arithmetic c.filter).rewriteTo (by simp [joint])
    | t::ts => exact solve c.filter (t::ts) (by simp) (by rwa [← h])
  apply (A.projectTo c.free).rewriteTo
  intro x
  constructor
  · rintro ⟨y,h,rfl⟩
    exact ⟨y,fun _ => rfl,h⟩
  · rintro ⟨y,eq,h⟩
    exact ⟨y,h,(funext eq).symm⟩

def formula (solve : Paths D) (F : Form D d) : Family F.atVec :=
  union F.body Disjunct.holds (fun c h => disjunct solve c (F.dim c h))

def solver (solve : Paths D) : Unary.Solver D d := fun F =>
  let A := formula solve F
  ⟨A.colours.map TailColour.toCombinationColour,by
    intro x hx
    obtain ⟨c,h,ok⟩ := A.covers x hx
    exact ⟨_,List.mem_map.mpr ⟨c,h,rfl⟩,ok⟩⟩

end Family
end AckermannBVASS
