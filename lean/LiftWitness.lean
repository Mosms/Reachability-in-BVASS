import RouteWitness
import ActivationBound
import FiniteBank

namespace AckermannBVASS.Siblings
open Rows Tail Inventory

variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n} {z : Mark q n}
    {H : Fin m → Effect d} {w : Vec d} {a : Fin q → Effect d}

def LiftData.raise (g : LiftData sel T b z h) (l : h ≤ t) : LiftData sel T b z t :=
  { g with bank := higher g.bank l, run := small_up g.run l, routes := g.routes.up l }

theorem LiftData.raise_factor (g : LiftData sel T b z h) (l : h ≤ t) :
    (g.raise l).factor R B = g.factor R B := rfl

theorem lift_data (cone : Cone sel T b H w) (ok : Cosets.charges T H a)
    (test : Cosets.eligible sel H a z.1 z.2 = true) :
    ∃ h, Nonempty (LiftData sel T b z h) := by
  obtain ⟨t,lat,eq⟩ := (Cosets.check_spec ..).mp test
  obtain ⟨raw⟩ := CycleBank.exists_of_tail (cone.walks z.1)
  obtain ⟨i,f⟩ := Inventory.bank raw
  obtain ⟨bank⟩ := f i (Nat.le_refl _)
  obtain ⟨j,g⟩ := routes_exist cone z.1
  obtain ⟨y,⟨u,r,v⟩,hi⟩ := cone.cofinal z.1 (fun _ => bank.buffer)
  let h := i+j+u.height
  refine ⟨h,⟨⟨m,H,w,addEffect (a z.1) t,y,j,higher bank (by unfold h; omega),
    cone.data z.1,?_,eq,⟨u,r,v,by unfold h; omega⟩,hi,g.up (by unfold h; omega)⟩⟩⟩
  intro x hx
  have e : addEffect (addEffect (a z.1) t) (negEffect (intVec x)) =
      addEffect t (negEffect (addEffect (intVec x) (negEffect (a z.1)))) := by
    funext j
    simp only [addEffect,negEffect]
    omega
  rw [e]
  exact lat.add (ok _ _ hx).neg

theorem fixed_data (cone : Cone sel T b H w) (ok : Cosets.charges T H a)
    (R B l : Nat) {C : List (Mark q d)} (valid : ∀ u ∈ C, Reach (system T) u.1 u.2) :
    ∃ k, ∀ z ∈ candidates q n l (fun v => Cosets.eligible sel H a v.1 v.2),
      ∃ g : LiftData sel (withLeaves T C) b z k, g.factor R B ≤ k := by
  let P := fun v : Mark q n => fun t =>
    ∃ g : LiftData sel (withLeaves T C) b v t, g.factor R B ≤ t
  let L := candidates q n l (fun v => Cosets.eligible sel H a v.1 v.2)
  have each (v) (m : v ∈ L) : ∃ t, P v t := by
    obtain ⟨i,⟨g⟩⟩ := lift_data (z := v) (leaf_cone valid cone) (leaf_charges valid ok)
      (List.mem_filter.mp m).2
    exact ⟨i+g.factor R B,g.raise (Nat.le_add_right ..),Nat.le_add_left ..⟩
  obtain ⟨t,f⟩ := finite_cap L each
  refine ⟨t,?_⟩
  intro v m
  obtain ⟨i,e,g,l⟩ := f v m
  exact ⟨g.raise e,Nat.le_trans l e⟩
end AckermannBVASS.Siblings
