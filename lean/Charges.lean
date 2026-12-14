import Cosets

namespace AckermannBVASS.Cosets
open Rows Siblings

variable (sel : Fin n → Fin d) (T : Table D d q) (H : Fin m → Effect d)
  (a : Fin q → Effect d)

def charges := ∀ p y, Reach (system T) p y →
  IntegerEffectSpan H (addEffect (intVec y) (negEffect (a p)))

def eligible (p : Fin q) := check sel H (a p)
def charts : LinearPresentation n := (List.finRange q).flatMap fun p => presentation sel H (a p)

variable {sel T H a}

theorem charge (ok : charges T H a) (h : Reach (system T) p x) :
    eligible sel H a p (project sel x) = true := by
  apply (check_spec ..).mpr
  refine ⟨_,ok p x h,?_⟩
  funext j
  simp only [Tail.mask,addEffect,negEffect,intVec,project]
  omega

theorem cover (ok : charges T H a) (h : Reach (system T) p x) :
    (charts sel H a).holds (project sel x) := by
  obtain ⟨c,mem,lin⟩ := (presentation_spec sel H (a p) (project sel x)).mpr
    ((check_spec ..).mp (charge ok h))
  exact ⟨c,List.mem_flatMap.mpr ⟨p,List.mem_finRange _,mem⟩,lin⟩

theorem lift {w : Vec d} (g : Tail.Cone sel T b H w) (ok : charges T H a)
    (test : eligible sel H a p z = true) (hit : Actual sel T b p z) :
    projection sel T p z := by
  obtain ⟨t,lat,eq⟩ := (check_spec ..).mp test
  apply Tail.activated (g.data p) _ hit
  refine ⟨_,?_,eq⟩
  intro y hy
  have e : addEffect (addEffect (a p) t) (negEffect (intVec y)) =
      addEffect t (negEffect (addEffect (intVec y) (negEffect (a p)))) := by
    funext j
    simp only [addEffect,negEffect]
    omega
  rw [e]
  exact lat.add (ok p y hy).neg

end AckermannBVASS.Cosets
