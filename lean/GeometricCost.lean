import RoomCost
namespace AckermannBVASS.Joint.PlaneRank
open LinearBVASS Effective

def Uniform (d k : Nat) := ∀ (V : OrdinaryVASS d) (r : Rank V 2),
  (geometric V r).val ≤ budget 2 k (size V)

def localBound (k : Nat) (z : Input (d+1)) :=
  budget 2 k z.child + (z.graph.states+1)*
    unitSize z.graph ((d+1)*budget 2 k z.child)

theorem local_cost (k : Nat) : Elementary Input.n (@localBound d k) := by
  have c : Elementary Input.n (fun z : Input (d+1) => budget 2 k z.child) :=
    Elementary.compose (p := Input.child)
      (show Elementary id (budget 2 k) from ⟨k,fun _ => Nat.le_refl _⟩) Input.child_cost
  exact c.plus ((Input.states.plus (LinearBVASS.fixed 1)).times
    (Input.unit ((LinearBVASS.fixed (d+1)).times c)))

theorem local_le (prev : Uniform d k) (V : OrdinaryVASS (d+1)) (r : Rank V 2)
    (h : Room V n) (c : strong V = true) :
    (geometric V r).val ≤ localBound k ⟨V,n,h⟩ := by
  let z : Input (d+1) := ⟨V,n,h⟩
  have small (i : Fin (d+1)) (B : Nat) (le : B ≤ z.bound) :
      (geometric (V.projectBounded i B) (projected_rank i B r)).val ≤ budget 2 k z.child :=
    Nat.le_trans (prev ..) (mono (Nat.le_refl _) (Nat.le_refl _) (z.fits i le))
  rw [geometric]
  simp only [c,↓reduceDIte]
  split
  · rename_i i e
    exact Nat.le_trans (small i _ (Nat.le_add_right ..)) (Nat.le_add_right ..)
  · let B := width V (buffer V)
    let f := fun i => (geometric (V.projectBounded i B) (projected_rank i B r)).val
    have a := sum_map (List.finRange (d+1)) f (n := budget 2 k z.child)
      (fun i _ => small i B (Nat.le_add_left ..))
    rw [List.length_finRange] at a
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Nat.mul_le_mul_left (V.states+1) (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _) _) _)

theorem state_cost (prev : Uniform d k)
    (l : ∀ z : Input (d+1), localBound k z ≤ budget 2 j z.n)
    (V : OrdinaryVASS (d+1)) (r : Rank V 2) (h : Room V n) :
    (geometric V r).val + 1 ≤ 2^V.states * (budget 2 j n + 1) := by
  by_cases c : strong V = true
  · have a := Nat.le_trans (local_le prev V r h c) (l _)
    exact Nat.le_trans (Nat.succ_le_succ a) (by
      have ht := Nat.mul_le_mul_right (budget 2 j n+1) (Nat.pow_pos (n := V.states) (by decide : 0 < 2))
      simpa using ht)
  · let C := Effective.cut V (fun g => c ((strong_spec ..).mpr g))
    have a := state_cost prev l (induced V C.left) (Joint.rank V _ r) (h.sub _ C.l)
    have b := state_cost prev l (induced V C.right) (Joint.rank V _ r) (h.sub _ C.r)
    have twice (x : Nat) (e : x < V.states) :
        2*(2^x * (budget 2 j n+1)) ≤ 2^V.states * (budget 2 j n+1) := by
      rw [← Nat.mul_assoc,Nat.mul_comm 2,← Nat.pow_succ]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) e)
    have u := Nat.le_trans (Nat.mul_le_mul_left 2 a) (twice _ C.l)
    have v := Nat.le_trans (Nat.mul_le_mul_left 2 b) (twice _ C.r)
    rw [geometric]
    simp only [c]
    change (geometric (induced V C.left) (Joint.rank V _ r)).val + 1 +
      (geometric (induced V C.right) (Joint.rank V _ r)).val + 1 ≤ _
    omega
termination_by V.states
decreasing_by all_goals first | exact C.l | exact C.r

theorem uniform (d : Nat) : ∃ k, Uniform d k := by
  induction d with
  | zero =>
    refine ⟨0,fun V r => ?_⟩
    rw [geometric]
    change V.states ≤ size V
    unfold size; omega
  | succ d ih =>
    obtain ⟨k,prev⟩ := ih
    obtain ⟨j,l⟩ := local_cost (d := d) k
    have s : Elementary (@size (d+1)) size := initial fun _ => Nat.le_refl _
    have c : Elementary (@size (d+1)) (fun v => budget 2 j (size v)) :=
      ⟨j,fun _ => Nat.le_refl _⟩
    have a := ((LinearBVASS.fixed 2).power s).times (c.plus (LinearBVASS.fixed 1))
    obtain ⟨m,f⟩ := a
    refine ⟨m,fun V r => ?_⟩
    have e := state_cost prev l V r room
    have b := Nat.mul_le_mul_right (budget 2 j (size V)+1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) (room (V := V)).states)
    exact Nat.le_trans (Nat.le_of_succ_le e) (Nat.le_trans b (f V))
end AckermannBVASS.Joint.PlaneRank
