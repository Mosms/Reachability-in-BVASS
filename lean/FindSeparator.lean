import Functional

namespace AckermannBVASS.Eliminate
open Relations Directions

def signed (x : Vec (d+d)) : Effect d :=
  fun j => (x (j.castAdd d) : Int) - x (j.natAdd d)

theorem encode (h : Effect d) : ∃ z, signed z = h := by
  refine ⟨pack (fun i => (h i).toNat) (fun i => (-h i).toNat),?_⟩
  funext j
  simp only [signed,pack_l,pack_r]
  omega

def term (a : Effect d) : AffineTerm (d+d) :=
  let l : AffineTerm (d+d) := ⟨renameRow d a (Fin.castAdd d),0⟩
  let r : AffineTerm (d+d) := ⟨renameRow d a (Fin.natAdd d),0⟩
  l.add (r.scale (-1))

theorem term_value (a : Effect d) (x : Vec (d+d)) :
    (term a).value x = dot (signed x) a := by
  let l := fun i : Fin d => (x (i.castAdd d) : Int)
  let r := fun i : Fin d => (x (i.natAdd d) : Int)
  have eq : signed x = addEffect l (fun i => (-1) * r i) := by
    funext j
    simp [signed,l,r,addEffect,Int.sub_eq_add_neg]
  rw [eq,dot_add,dot_mul,swap l,swap r]
  simp only [term,AffineTerm.value_add,AffineTerm.value_scale]
  simp only [AffineTerm.value,affine_rename]
  simp [dot,weightedEffect,affine,l,r]

variable (sel : Fin n → Fin d) (H : Fin m → Effect d)

def nonpositive (a : AffineTerm n) : Presburger n := .le a.coefficients a.constant

def search : Presburger (d+d) :=
  .and (Presburger.all (((List.finRange d).filter fun j => !seen sel j).map fun j =>
      nonpositive (term (unitCoeff j 1))))
    (.and (Presburger.all ((List.finRange m).map fun i =>
      nonpositive ((term (H i)).scale (-1))))
      (.not (Invariant.zeros (fun i => term (H i)))))

theorem search_spec (z : Vec (d+d)) :
    (search sel H).holds z ↔ Separator sel H (signed z) := by
  have ev (a : AffineTerm (d+d)) : (nonpositive a).holds z ↔ a.value z ≤ 0 := Iff.rfl
  have unit (i : Fin d) : dot (signed z) (unitCoeff i 1) = signed z i := by
    rw [swap,dot_unit,Int.one_mul]
  rw [criterion]
  simp only [search,Presburger.holds,Presburger.all_correct,List.forall_mem_map,
    List.mem_filter,List.mem_finRange,true_and,Bool.not_eq_true',forall_const,ev,
    Invariant.zeros_iff,AffineTerm.value_scale,term_value,unit]
  apply and_congr_right
  intro _
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  omega

def find (closed : Siblings.Closed H sel) (miss : ¬ ∃ u, Valid sel H u) :
    {h : Effect d // Separator sel H h} := by
  let L := (search sel H).minimalPoints
  have ne : L ≠ [] := by
    obtain ⟨h,s⟩ := exists_separator closed miss
    obtain ⟨z,rfl⟩ := encode h
    obtain ⟨y,hy,_⟩ := dominated_minimal ((search_spec ..).mpr s)
    have mem : y ∈ L := ((search sel H).minimalPoints_correct y).mpr hy
    intro nil; rw [nil] at mem; contradiction
  exact ⟨_,(search_spec sel H (L.head ne)).mp
    (((search sel H).minimalPoints_correct _).mp (List.head_mem ne)).1⟩

end AckermannBVASS.Eliminate
