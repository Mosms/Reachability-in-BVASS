import Charts

namespace AckermannBVASS.Charts
open Eliminate Siblings Rows Relations
variable (H : Fin m → Effect d) (a : Effect d) (y : Vec d)

def patch : LinearPresentation d :=
  proj (Fin.castAdd (m+m)) (arith (.and (Cosets.equations id H a).formula
    ((Presburger.and (above y) (filterRows H)).rename (Fin.castAdd (m+m)))))

def Fair (x : Vec d) := ∀ g ∈ DualBasis.rows H, 0 ≤ dot g.val (intVec x)

theorem patch_spec (x : Vec d) : (patch H a y).holds x ↔
    Cosets.member id H a x ∧ dominates x y ∧ Fair H x := by
  have f (z : Vec d) : (filterRows H).holds z ↔ Fair H z := by
    simp only [filterRows,Fair,Presburger.all_correct,List.forall_mem_map,Presburger.holds,eval]
    exact forall_congr' fun g => forall_congr' fun _ => by omega
  rw [patch,proj_spec,Cosets.spec]
  simp only [imageAt,correct,Presburger.holds,EquationSystem.formula_correct,
    Presburger.rename_correct,above_spec,f]
  constructor
  · rintro ⟨t,⟨ht,h⟩,rfl⟩
    exact ⟨⟨t,ht,rfl⟩,h⟩
  · rintro ⟨⟨t,ht,rfl⟩,h⟩
    exact ⟨t,⟨ht,h⟩,rfl⟩

variable {T : Table D d q} (solve : Unary.Solver D d) (A : Output id T b) (p : Fin q)

def pieces : LinearPresentation d :=
  ((UnaryPrune.early (graph solve id T A.marks) b).filter (fun t => t.1 == p)).flatMap
    fun t => patch H a t.2

theorem pieces_spec (x : Vec d) : (pieces H a solve A p).holds x ↔
    Cosets.member id H a x ∧ Actual id T b p x ∧ Fair H x := by
  have hit : Actual id T b p x ↔
      BasisCovers (UnaryPrune.early (graph solve id T A.marks) b) (p,x) := by
    rw [← basisCoversB_correct]
    exact ⟨success_of_actual solve A.cover,actual_of_success A.real⟩
  rw [hit]
  constructor
  · rintro ⟨c,mem,hx⟩
    obtain ⟨t,ht,hc⟩ := List.mem_flatMap.mp mem
    obtain ⟨l,e⟩ := List.mem_filter.mp ht
    obtain ⟨lat,ge,f⟩ := (patch_spec ..).mp ⟨c,hc,hx⟩
    exact ⟨lat,⟨t,l,(beq_iff_eq (α := Fin q)).mp e,ge⟩,f⟩
  · rintro ⟨lat,⟨t,mem,e,le⟩,f⟩
    obtain ⟨c,hc,hx⟩ := (patch_spec H a t.2 x).mpr ⟨lat,le,f⟩
    exact ⟨c,List.mem_flatMap.mpr ⟨t,List.mem_filter.mpr ⟨mem,(beq_iff_eq (α := Fin q)).mpr e⟩,hc⟩,hx⟩

end AckermannBVASS.Charts
