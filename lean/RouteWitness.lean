import FixedReturn
import LeafCone
namespace AckermannBVASS.Tail
open Rows Siblings Inventory
variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n} {p : Fin q}
    {H : Fin m → Effect d} {w : Vec d}

theorem finite_cap {P : α → Nat → Prop} (L : List α) (f : ∀ x ∈ L, ∃ k, P x k) :
    ∃ K, ∀ x ∈ L, ∃ k ≤ K, P x k := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons x L ih =>
    obtain ⟨k,g⟩ := f x List.mem_cons_self
    obtain ⟨t,u⟩ := ih (fun y m => f y (List.mem_cons_of_mem _ m))
    refine ⟨k+t,?_⟩
    intro y m
    rcases List.mem_cons.mp m with rfl | a
    · exact ⟨k,by omega,g⟩
    obtain ⟨j,l,h⟩ := u y a
    exact ⟨j,by omega,h⟩

def Access (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n) (p r : Fin q) (k : Nat) :=
  (∃ v, EffectWalk (short T k) p r v ∧ v.length ≤ k ∧ wordMagnitude v ≤ k ∧
    wordMagnitude (v.map (mask sel)) ≤ k) ∧ SmallNegative sel (short T k) b r k

theorem access_one (g : Cone sel T b H w) (p r : Fin q) : ∃ k, Access sel T b p r k := by
  obtain ⟨v,t⟩ := g.conn p r
  obtain ⟨u,e,l,s⟩ := g.neg r
  obtain ⟨i,h⟩ := Inventory.finite t
  obtain ⟨j,f⟩ := Inventory.finite e
  let k := i+j+v.length+wordMagnitude v+wordMagnitude (v.map (mask sel))+u.length+wordMagnitude u
  exact ⟨k,⟨v,enlarge (by unfold k; omega) h,by unfold k; omega,by unfold k; omega,
    by unfold k; omega⟩,u,enlarge (by unfold k; omega) f,l,s,by unfold k; omega,by unfold k; omega⟩

theorem routes_exist (g : Cone sel T b H w) (p : Fin q) : ∃ k, Routes sel T b p k k := by
  obtain ⟨k,h⟩ := finite_cap (P := Access sel T b p) (List.finRange q)
    (fun r _ => access_one g p r)
  refine ⟨k,?_⟩
  constructor
  · intro r
    obtain ⟨j,l,⟨v,t,e,a,m⟩,_⟩ := h r (List.mem_finRange _)
    exact ⟨v,enlarge l t,by omega,by omega,by omega⟩
  intro r
  obtain ⟨j,l,_,v,t,e,a,u,m⟩ := h r (List.mem_finRange _)
  exact ⟨v,enlarge l t,e,a,by omega,by omega⟩

theorem Routes.up (g : Routes sel T b p h k) (l : h ≤ t) : Routes sel T b p t k := by
  constructor
  · intro r
    obtain ⟨v,e,m⟩ := g.conn r
    exact ⟨v,enlarge l e,m⟩
  intro r
  obtain ⟨v,e,m⟩ := g.neg r
  exact ⟨v,enlarge l e,m⟩

end AckermannBVASS.Tail
