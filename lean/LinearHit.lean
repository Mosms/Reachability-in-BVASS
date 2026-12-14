import OpenChoice
namespace AckermannBVASS.Joint
open Effective

def LinearCost (f : Nat → Nat) := ∃ c, ∀ n, f n ≤ c*(n+1)
theorem LinearCost.const (k : Nat) : LinearCost (fun _ => k) :=
  ⟨k,fun n => by rw [Nat.mul_succ]; exact Nat.le_add_left ..⟩
theorem LinearCost.arg : LinearCost (fun n => n) := ⟨1,by simp⟩
theorem LinearCost.plus (a : LinearCost f) (b : LinearCost g) :
    LinearCost (fun n => f n + g n) := by
  obtain ⟨i,h⟩ := a
  obtain ⟨j,t⟩ := b
  exact ⟨i+j,fun n => by rw [Nat.add_mul]; exact Nat.add_le_add (h n) (t n)⟩
theorem LinearCost.left (k : Nat) (a : LinearCost f) :
    LinearCost (fun n => k * f n) := by
  obtain ⟨i,h⟩ := a
  exact ⟨k*i,fun n => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (h n)⟩
theorem LinearCost.right (k : Nat) (a : LinearCost f) :
    LinearCost (fun n => f n * k) := by
  simpa only [Nat.mul_comm k] using a.left k

variable {V : OrdinaryVASS d} {p : Fin V.states} {w : Effect d}

theorem start_linear (b : CycleBank V.edge p V.generators w) : LinearCost (startAt b) := by
  unfold startAt CycleBank.threshold
  have a := LinearCost.arg.plus (.const (overhead V b.buffer))
  have t := ((a.left d).plus (.const (b.period * edgeMagnitude w))).left d
  have u := (t.left (Small.price V.generators)).right b.period
  exact (LinearCost.const (reachCost V b.buffer + reachCost V.reversed b.buffer)).plus u

theorem path_linear (b : CycleBank V.edge p V.generators w) : LinearCost (pathCost b) := by
  unfold pathCost CycleBank.cost Short.charge
  exact ((LinearCost.const _).plus (((LinearCost.arg.left _).plus (.const _)).right _)).plus (.const _)

def HitBound (a : Atom n) (P : List (Vec n)) (c : Nat) :=
  ∀ x, OpenAt a (x,P) → ∀ k ≥ c*(norm x+1), ∀ j ≥ c*(k+1),
    hit a (along (x,P) k) j = true

theorem HitBound.up (h : HitBound a P c) (le : c ≤ b) : HitBound a P b :=
  fun _ ok k hk j hj => h _ ok k (Nat.le_trans (Nat.mul_le_mul_right _ le) hk)
    j (Nat.le_trans (Nat.mul_le_mul_right _ le) hj)

theorem hit_linear (a : Atom n) (P : List (Vec n)) : ∃ c, HitBound a P c := by
  by_cases e : ∃ x, OpenAt a (x,P)
  · obtain ⟨x,ret,g⟩ := e
    obtain ⟨b⟩ := CycleBank.exists_of_tail (tail g.strong g.strict a.test.source)
    obtain ⟨s,hs⟩ := start_linear b
    obtain ⟨t,ht⟩ := path_linear b
    refine ⟨s+t,?_⟩
    rintro y ⟨u,h⟩ k hk j hj
    have l := Nat.le_trans (hs (norm y)) (Nat.le_trans
      (Nat.mul_le_mul_right _ (Nat.le_add_right s t)) hk)
    obtain ⟨w,len,m,r⟩ := short_bridge h b k l
    exact (runs_spec ..).mpr ⟨w,Nat.le_trans len (Nat.le_trans (ht k)
      (Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_add_left t s)) hj)),m,r⟩
  · exact ⟨0,fun x h => False.elim (e ⟨x,h⟩)⟩
end AckermannBVASS.Joint
