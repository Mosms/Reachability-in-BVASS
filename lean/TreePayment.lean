import FiniteSpines
namespace AckermannBVASS.Executable
open Rank Rows Batch Inventory

structure Payment (T : Table D d q) (p : Fin q) (a b : Effect d) (m : Nat) where
  k : Nat
  n : Nat
  pos : 0 < n
  div : m ∣ n
  word : List (Effect d)
  valid : EffectWalk (short T k) p p word
  eq : wordEffect word = addEffect b (scaleEffect n a)

variable {T : Table D d q} {p : Fin q} {H : Fin s → Effect d}
def payment (solve : Unary.Solver D d) (a b : Effect d) (m : Nat) (pos : 0 < m)
    (tail : TailEffect (Tail.edge T) p H a) (lat : InEffectLattice H b) :
    Payment T p a b m := by
  let list := fun k => Joint.words (graph solve T k) p p k
  let test := fun n w => effectEq (wordEffect w) (addEffect b (scaleEffect n a))
  let find := fun k n => decide (0 < n ∧ m ∣ n) && (list k).any (test n)
  have ex : ∃ k, (List.range (k+1)).any (find k) = true := by
    obtain ⟨N,h⟩ := tail b lat
    let n := m*(N+1)
    have ge : N+1 ≤ n := by simpa [n] using Nat.mul_le_mul_right (N+1) pos
    obtain ⟨w,g,e⟩ := h n (by omega)
    obtain ⟨K,t⟩ := eventuallyWalk solve T g
    let k := n + K + w.length
    refine ⟨k,List.any_eq_true.mpr ⟨n,List.mem_range.mpr (by unfold k; omega),?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨by omega,Nat.dvd_mul_right ..⟩,
      List.any_eq_true.mpr ⟨w,(Joint.words_spec ..).mpr
        ⟨by unfold k; omega,t _ (by unfold k; omega)⟩,(effectEq_correct ..).mpr e⟩⟩
  let k := Joint.seek _ ex
  let n := Joint.pick _ _ (List.any_eq_true.mp k.property)
  have t := Bool.and_eq_true_iff.mp n.property.2
  let w := Joint.pick _ _ (List.any_eq_true.mp t.2)
  have f := of_decide_eq_true t.1
  exact ⟨k.val,n.val,f.1,f.2,w.val,
    extendsWalk solve T ((Joint.words_spec ..).mp w.property.1).2,
    (effectEq_correct ..).mp w.property.2⟩

structure Return (T : Table D d q) (p : Fin q) (b s : Vec d) (m B : Nat) where
  k : Nat
  M : Nat
  large : 2 ≤ M
  multiple : m ∣ M
  base : Height.small (system T) k p b
  high : ∃ z, (∀ j, B ≤ z j) ∧ Height.small (system T) k p z ∧
    Executes (short T k) p p z (add b (nsmul M s))

def returnAt (solve : Unary.Solver D d) (b s : Vec d) (m B : Nat) (pos : 0 < m)
    (base : Reach (system T) p b)
    (ex : ∃ N, ∀ M ≥ N, ∃ z, (∀ j, B ≤ z j) ∧ Reach (system T) p z ∧
      Executes (Tail.edge T) p p z (add b (nsmul M s))) :
    Return T p b s m B := by
  let test := fun k M (z : Vec d) => decide (2 ≤ M ∧ m ∣ M ∧ ∀ j, B ≤ z j) &&
    rootsAt solve T p b k && rootsAt solve T p z k &&
    Joint.runs (graph solve T k) p p z (add b (nsmul M s)) k
  let find := fun k M => (boxVectors k d).any (test k M)
  have hit : ∃ k, (List.range (k+1)).any (find k) = true := by
    obtain ⟨N,h⟩ := ex
    let M := m*(N+2)
    have ge : N+2 ≤ M := by simpa [M] using Nat.mul_le_mul_right (N+2) pos
    obtain ⟨z,hi,rz,w,t,f⟩ := h M (by omega)
    obtain ⟨A,ha⟩ := eventualRoot solve T base
    obtain ⟨C,hc⟩ := eventualRoot solve T rz
    obtain ⟨E,he⟩ := eventuallyWalk solve T t
    let k := M+A+C+E+norm z+w.length
    refine ⟨k,List.any_eq_true.mpr ⟨M,List.mem_range.mpr (by unfold k; omega),
      List.any_eq_true.mpr ⟨z,(boxVectors_correct ..).mpr (fun j => by
        have := norm_covers z j; unfold k; omega),?_⟩⟩⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,Joint.runs_spec (graph solve T _) p p]
    exact ⟨⟨⟨⟨by omega,Nat.dvd_mul_right ..,hi⟩,ha _ (by unfold k; omega)⟩,
      hc _ (by unfold k; omega)⟩,w,by unfold k; omega,he _ (by unfold k; omega),f⟩
  let k := Joint.seek _ hit
  let M := Joint.pick _ _ (List.any_eq_true.mp k.property)
  let z := Joint.pick _ _ (List.any_eq_true.mp M.property.2)
  have h := z.property.2
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,Joint.runs_spec (graph solve T _) p p,roots_spec] at h
  refine ⟨k.val,M.val,h.1.1.1.1,h.1.1.1.2.1,h.1.1.2,z.val,h.1.1.1.2.2,h.1.2,?_⟩
  obtain ⟨w,_,t,f⟩ := h.2
  exact ⟨w,extendsWalk solve T t,f⟩
end AckermannBVASS.Executable
