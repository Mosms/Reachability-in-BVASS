import Subsets

namespace AckermannBVASS.Siblings
open Cosets

def Closed (H : Fin m → Effect d) (sel : Fin n → Fin d) :=
  ∃ w, IntegerEffectSpan H (intVec w) ∧ Tail.Direction sel w

theorem full_closed (H : Fin m → Effect d) : Closed H id :=
  ⟨zero _,⟨_,weightedEffect_zero H⟩,fun i => ⟨fun _ => ⟨i,rfl⟩,fun _ => rfl⟩⟩

variable {sel : Fin n → Fin d} {H : Fin m → Effect d} {a : Fin q → Effect d}

theorem period_lift (mem : v ∈ periods (charts sel H a)) :
    ∃ u, IntegerEffectSpan H u ∧ Tail.mask sel u = intVec v := by
  obtain ⟨c,hc,hv⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨p,_,h⟩ := List.mem_flatMap.mp hc
  obtain ⟨l,eq⟩ := monoidSum_of_mem c.2 v hv
  have base : Linear c.1 c.2 c.1 := by
    refine ⟨fun _ => 0,?_⟩
    rw [monoidSum_zero]
    funext i; simp [add,zero]
  have step : Linear c.1 c.2 (add c.1 v) := ⟨l,by rw [eq]⟩
  obtain ⟨x,hx,ex⟩ := (presentation_spec ..).mp ⟨c,h,base⟩
  obtain ⟨y,hy,ey⟩ := (presentation_spec ..).mp ⟨c,h,step⟩
  refine ⟨_,hy.add hx.neg,?_⟩
  funext j
  have := congrFun ex j
  have := congrFun ey j
  simp only [Tail.mask,addEffect,intVec,negEffect,add] at *
  omega

theorem child_closed (parent : Closed H sel) (mem : v ∈ periods (charts sel H a)) :
    Closed H (fun i => sel ((zerosOf v).get i)) := by
  obtain ⟨w,lat,dir⟩ := parent
  obtain ⟨u,hu,eq⟩ := period_lift mem
  let K := edgeMagnitude u + 1
  let g := addEffect u (scaleEffect K (intVec w))
  have on (j : Fin n) : g (sel j) = (v j : Int) := by
    have e : u (sel j) = (v j : Int) := congrFun eq j
    simp [g,addEffect,scaleEffect,intVec,(dir _).mpr ⟨j,rfl⟩,e]
  have off (i : Fin d) (no : ¬ ∃ j, sel j = i) : 0 < g i := by
    have nz : w i ≠ 0 := fun e => no ((dir i).mp e)
    have mul := Nat.mul_le_mul_left K (show 1 ≤ w i by omega)
    rw [Nat.mul_one] at mul
    have := edge_abs_le u i
    simp only [g,addEffect,scaleEffect,intVec,← Int.natCast_mul]
    unfold K at *
    omega
  let y : Vec d := fun i => (g i).toNat
  have cast : intVec y = g := by
    funext i
    apply Int.toNat_of_nonneg
    by_cases has : ∃ j, sel j = i
    · obtain ⟨j,rfl⟩ := has
      rw [on]; omega
    · have := off i has; omega
  refine ⟨y,by rw [cast]; exact hu.add (lat.scale K),?_⟩
  have ys (j : Fin n) : y (sel j) = v j := Int.ofNat_inj.mp ((congrFun cast _).trans (on j))
  intro i
  constructor
  · intro e
    by_cases has : ∃ j, sel j = i
    · obtain ⟨j,rfl⟩ := has
      rw [ys] at e
      obtain ⟨k,hk⟩ := (zeros_spec v j).mp e
      exact ⟨k,congrArg sel hk⟩
    · have := off i has
      simp only [y] at e
      omega
  · rintro ⟨k,rfl⟩
    rw [ys]
    exact (zeros_spec ..).mpr ⟨k,rfl⟩

end AckermannBVASS.Siblings
