import PathReplace

namespace AckermannBVASS.Joint
open Invariant

def inChart (L : LinearChart n) : Presburger n :=
  Presburger.bind n L.2.length (zeros fun j =>
    let row : Effect L.2.length := fun i => L.2.get i j
    let term : AffineTerm (n+L.2.length) :=
      ⟨renameRow _ row (leftVars n),L.1 j⟩
    term.add ((coord (rightVars _ j)).scale (-1)))

theorem coeff (P : List (Vec n)) (c : Vec P.length) (j : Fin n) :
    (List.ofFn fun i => (P.get i j : Int) * c i).sum = (monoidSum P c j : Int) := by
  induction P with
  | nil => simp [monoidSum]
  | cons p P ih =>
    rw [List.ofFn_succ,List.sum_cons,monoidSum_cons]
    have h := ih (fun i => c i.succ)
    simp only [List.get_cons_zero,add,nsmul,Int.natCast_add,Int.natCast_mul]
    rw [← h,Int.mul_comm]; rfl

theorem inChart_spec (L : LinearChart n) (x : Vec n) : (inChart L).holds x ↔ L.holds x := by
  rw [inChart,Presburger.bind_correct]
  apply exists_congr
  intro c
  rw [zeros_iff,funext_iff]
  simp only [AffineTerm.value_add,AffineTerm.value_scale,coord_eval,prependValues_right]
  simp only [AffineTerm.value,affine_rename,prependValues_left]
  simp only [affine,coeff,add]
  apply forall_congr'
  intro j
  omega

def chart (L : LinearChart n) (A : List (Atom n)) (x : Vec n) :=
  L.holds x ∧ tests A x

theorem smaller (L : LinearChart n) (A : List (Atom n)) (ih : Earlier (A.map Atom.level))
    (h : ∃ a ∈ A, Reduce a L.holds) : Solved (chart L A) := by
  obtain ⟨a,m,h⟩ := h
  have eq : (inChart L).holds = L.holds := funext fun x => propext (inChart_spec ..)
  rw [← eq] at h
  obtain ⟨F⟩ := replace (inChart L) A ih m h
  exact ⟨F.rewriteTo (by simp only [solution,eq,chart,iff_self,forall_const])⟩

end AckermannBVASS.Joint
