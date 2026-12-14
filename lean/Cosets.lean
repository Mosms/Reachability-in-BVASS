import BoxSolve
import BasisLift

namespace AckermannBVASS.Cosets
open Rows Relations Invariant Tail

variable (sel : Fin n → Fin d) (H : Fin m → Effect d) (a : Effect d)

def row (j : Fin n) : AffineTerm (n+(m+m)) :=
  let v := fun i => H i (sel j)
  let l : AffineTerm (n+(m+m)) :=
    ⟨renameRow m v (fun i => (i.castAdd m).natAdd n),a (sel j)⟩
  let r : AffineTerm (n+(m+m)) :=
    ⟨renameRow m v (fun i => (i.natAdd m).natAdd n),0⟩
  (l.add (r.scale (-1))).add ((coord (j.castAdd _)).scale (-1))

def equations : EquationSystem (n+(m+m)) := (List.finRange n).map (row sel H a)

theorem eval (x : Vec n) (u v : Vec m) (j : Fin n) :
    (row sel H a j).value (pack x (pack u v)) =
      a (sel j) + weightedEffect H (fun i => (u i : Int) - v i) (sel j) - x j := by
  have h : weightedEffect H (fun i => (u i : Int) - v i) =
      addEffect (weightedEffect H (intVec u)) (negEffect (weightedEffect H (intVec v))) := by
    have e := weightedEffect_add H (intVec u) (fun i => (-1) * intVec v i)
    rw [weightedEffect_scale] at e
    unfold negEffect
    simpa [intVec,Int.sub_eq_add_neg] using e
  rw [h]
  simp only [row,AffineTerm.value_add,AffineTerm.value_scale,coord_eval,pack_l]
  simp only [AffineTerm.value,affine_rename,pack_l,pack_r]
  simp only [affine,weightedEffect,addEffect,
    negEffect,intVec,Int.mul_comm]
  omega

def member (z : Vec n) :=
  ∃ t, IntegerEffectSpan H t ∧ Tail.mask sel (addEffect a t) = intVec z

theorem spec (z : Vec n) :
    member sel H a z ↔ imageAt (Fin.castAdd (m+m)) (equations sel H a).holds z := by
  simp only [imageAt,EquationSystem.holds,equations,List.forall_mem_map,List.mem_finRange,forall_const]
  constructor
  · rintro ⟨_,⟨c,rfl⟩,eq⟩
    let u := fun i => (c i).toNat
    let v := fun i => (-c i).toNat
    have diff : (fun i => (u i : Int) - v i) = c := by funext i; unfold u v; omega
    refine ⟨pack z (pack u v),fun j => ?_,funext fun j => pack_l ..⟩
    rw [eval,diff]
    exact Int.sub_eq_zero.mpr (congrFun eq j)
  · rintro ⟨y,h,rfl⟩
    obtain ⟨x,s,rfl⟩ := splitVec y
    obtain ⟨u,v,rfl⟩ := splitVec s
    refine ⟨_,⟨fun i => (u i : Int) - v i,rfl⟩,?_⟩
    funext j
    have g := h j
    rw [eval] at g
    simp only [intVec,Tail.mask,project,addEffect,pack_l]
    omega

def presentation : LinearPresentation n :=
  let f := Fin.castAdd (m+m) (n := n)
  (Small.present (equations sel H a)).map fun c => (project f c.1,c.2.map (project f))

theorem presentation_spec (z : Vec n) :
    (presentation sel H a).holds z ↔ member sel H a z := by
  rw [spec]
  simp only [presentation,LinearPresentation.holds,List.mem_map,imageAt]
  constructor
  · rintro ⟨_,⟨c,mem,rfl⟩,ok⟩
    obtain ⟨y,hy,proj⟩ := (linear_project_iff ..).mp ok
    exact ⟨y,(Small.present_spec ..).mp ⟨c,mem,hy⟩,proj⟩
  · rintro ⟨y,h,rfl⟩
    obtain ⟨c,mem,hy⟩ := (Small.present_spec ..).mpr h
    exact ⟨_,⟨c,mem,rfl⟩,(linear_project_iff ..).mpr ⟨y,hy,rfl⟩⟩

def check (z : Vec n) :=
  inhabitedFormula (.and (equations sel H a).formula
    (zeros fun j => (coord (j.castAdd (m+m))).add (.const _ (-(z j : Int)))))

theorem check_spec (z : Vec n) : check sel H a z = true ↔ member sel H a z := by
  rw [check,inhabited_iff,spec]
  simp only [Presburger.holds,EquationSystem.formula_correct,zeros_iff,AffineTerm.value_add,
    AffineTerm.value_const,coord_eval,imageAt]
  apply exists_congr
  intro x
  refine and_congr_right (fun _ => ⟨fun h => funext fun j => ?_,?_⟩)
  · have := h j
    unfold project
    omega
  · rintro rfl j
    unfold project
    omega

end AckermannBVASS.Cosets
