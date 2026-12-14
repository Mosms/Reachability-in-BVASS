import BankCost
namespace AckermannBVASS.Joint
open LinearBVASS UnaryPrune

theorem reverse_W (V : OrdinaryVASS d) : W V.reversed = W V := by
  simp [W,OrdinaryVASS.reversed,Edge.reversed,edgeMagnitude,negEffect,Function.comp_def]

namespace Instance

theorem access : Elementary input (fun z => reachSize z.V z.b.buffer) := by
  have u := buffer.plus (states.times weight)
  have v := ((LinearBVASS.fixed 2).plus (states.plus (u.plus weight))).power
    ((LinearBVASS.fixed 12).times ((LinearBVASS.fixed 2).power dim))
  apply (v.plus states).smaller
  intro z
  unfold reachSize bound cutoff
  apply Nat.add_le_add_right
  apply Nat.pow_le_pow_left
  have a := norm_upper (fun _ : Fin z.d => z.b.buffer+z.V.states*W z.V)
    (fun _ => Nat.le_refl _)
  omega

theorem back : Elementary input (fun z => reachSize z.V.reversed z.b.buffer) := by
  have e {r : Nat} (V : OrdinaryVASS r) (B) : reachSize V.reversed B = reachSize V B := by
    unfold reachSize bound
    rw [reverse_W]
  simp only [e]
  exact access

theorem start : Elementary input (fun z => startAt z.b 1) := by
  have a := buffer
  have b := access
  have c := back
  have f := factors
  have p := limit.smaller (fun z => z.period)
  unfold startAt CycleBank.threshold Small.price reachCost overhead
  simp only [reverse_W]
  elem_bank

theorem run : Elementary input (fun z => pathCost z.b 1) := by
  have a := access
  have b := back
  have l := bank_len
  unfold pathCost CycleBank.cost Short.charge
  simp only [List.length_finRange]
  elem_bank
end Instance

def AtOne (f : Nat → Nat) := ∀ n, f n ≤ f 1*(n+1)
theorem AtOne.const (k : Nat) : AtOne (fun _ => k) :=
  fun n => by rw [Nat.mul_succ]; exact Nat.le_add_left ..
theorem AtOne.arg : AtOne (fun n => n) := by simp [AtOne]
theorem AtOne.plus (a : AtOne f) (b : AtOne g) : AtOne (fun n => f n + g n) :=
  fun n => by rw [Nat.add_mul]; exact Nat.add_le_add (a n) (b n)
theorem AtOne.left (k : Nat) (a : AtOne f) : AtOne (fun n => k * f n) :=
  fun n => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (a n)
theorem AtOne.right (k : Nat) (a : AtOne f) : AtOne (fun n => f n * k) :=
  fun n => by rw [Nat.mul_right_comm (f 1)]; exact Nat.mul_le_mul_right _ (a n)

theorem at_start (z : Instance) : AtOne (startAt z.b) := by
  unfold startAt CycleBank.threshold
  have a := AtOne.arg.plus (.const (overhead z.V z.b.buffer))
  have t := ((a.left z.d).plus (.const (z.b.period * edgeMagnitude z.w))).left z.d
  have u := (t.left (Small.price z.V.generators)).right z.b.period
  exact (AtOne.const (reachCost z.V z.b.buffer + reachCost z.V.reversed z.b.buffer)).plus u

theorem at_path (z : Instance) : AtOne (pathCost z.b) := by
  unfold pathCost CycleBank.cost Short.charge
  exact ((AtOne.const _).plus (((AtOne.arg.left _).plus (.const _)).right _)).plus (.const _)

theorem instance_bound :
    ∃ k, ∀ z : Instance, ∀ n, startAt z.b n ≤ budget 2 k z.input*(n+1) ∧
      pathCost z.b n ≤ budget 2 k z.input*(n+1) := by
  obtain ⟨k,g⟩ := Instance.start.plus Instance.run
  exact ⟨k,fun z n => ⟨Nat.le_trans (at_start z n) (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.le_add_right ..) (g z))),Nat.le_trans (at_path z n) (Nat.mul_le_mul_right _
    (Nat.le_trans (Nat.le_add_left ..) (g z)))⟩⟩
end AckermannBVASS.Joint
