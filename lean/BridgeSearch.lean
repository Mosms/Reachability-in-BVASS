import PayCycle
namespace AckermannBVASS.Joint
open Siblings

structure CrossingAt (V : OrdinaryVASS d) (p q : Fin V.states) (x y u v : Vec d) (a B : Nat) where
  size : Nat
  pos : 0 < size
  divides : a ∣ size
  center : Vec d
  high : ∀ j, B ≤ center j
  enter : Executes V.edge p p (add x (nsmul size u)) center
  leave : Executes V.edge p q center (add y (nsmul size v))

variable {V : OrdinaryVASS d} {p q : Fin V.states} {x y u v : Vec d}

def findCrossing (a B : Nat) (pos : 0 < a) (ex : ∃ N : Nat, ∀ k ≥ N, ∃ z : Vec d,
    Executes V.edge p p (add x (nsmul k u)) z ∧ (∀ j, B ≤ z j) ∧
    Executes V.edge p q z (add y (nsmul k v))) : CrossingAt V p q x y u v a B := by
  let test := fun n k (z : Vec d) => decide (0 < k ∧ a ∣ k ∧ ∀ j, B ≤ z j) &&
    runs V p p (add x (nsmul k u)) z n && runs V p q z (add y (nsmul k v)) n
  let find := fun n k => (boxVectors n d).any (test n k)
  have hit : ∃ n, (List.range (n+1)).any (find n) = true := by
    obtain ⟨N,h⟩ := ex
    let k := a * (N+1)
    have ge : N+1 ≤ k := by simpa [k] using Nat.mul_le_mul_right (N+1) pos
    obtain ⟨z,⟨w,g,t⟩,big,r,l,s⟩ := h k (by omega)
    let n := k + norm z + w.length + r.length
    refine ⟨n,List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by unfold n; omega),
      List.any_eq_true.mpr ⟨z,(boxVectors_correct ..).mpr (fun j => by
        have := norm_covers z j; unfold n; omega),?_⟩⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true
      ⟨by omega,⟨_,rfl⟩,big⟩,(runs_spec ..).mpr ⟨w,by unfold n; omega,g,t⟩⟩,
      (runs_spec ..).mpr ⟨r,by unfold n; omega,l,s⟩⟩
  let n := seek _ hit
  let k := pick _ _ (List.any_eq_true.mp n.property)
  let z := pick _ _ (List.any_eq_true.mp k.property.2)
  have h := z.property.2
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,runs_spec] at h
  refine ⟨k.val,h.1.1.1,h.1.1.2.1,z.val,h.1.1.2.2,?_,?_⟩
  · obtain ⟨w,_,l,t⟩ := h.1.2
    exact ⟨w,l,t⟩
  · obtain ⟨w,_,l,t⟩ := h.2
    exact ⟨w,l,t⟩

theorem across (C : Paid V p (gain u v) (fun _ => 0))
    (A : CrossingAt V p q x y u v (a*C.count) (B + wordMagnitude C.word))
    (k : Nat) (pos : 0 < k) (multiple : A.size ∣ k) :
    ∃ z, Executes V.edge p p (add x (nsmul k u)) z ∧ (∀ j, B ≤ z j) ∧
      Executes V.edge p q z (add y (nsmul k v)) := by
  have le := Nat.le_of_dvd pos multiple
  have div := Nat.dvd_trans (Nat.dvd_mul_left C.count a) A.divides
  have dv := Nat.dvd_sub (Nat.dvd_trans div multiple) div
  let m := k - A.size
  have eq (x w : Vec d) : add x (nsmul k w) = add (add x (nsmul A.size w)) (nsmul m w) := by
    have e : k = A.size + m := by unfold m; omega
    conv => lhs; rw [e]
    funext j; simp [add,nsmul,Nat.add_mul,Nat.add_assoc]
  rw [eq,eq]
  exact ⟨_,A.enter.translate _,fun j =>
    Nat.le_trans (Nat.le_trans (Nat.le_add_right ..) (A.high j)) (Nat.le_add_right ..),
    (C.transfer A.center (fun j => Nat.le_trans (Nat.le_add_left ..) (A.high j)) m dv).append
      (A.leave.translate _)⟩
end AckermannBVASS.Joint
