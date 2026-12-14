import RayResource
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

variable (R : RayResource s sel T p H a w b)

theorem ray_run {k : Nat} (le : rayLimit s*(norm a+1) ≤ k) (R : RayResource s sel T p H a w b) :
    Short.Run (short T s) p p R.y (add a (nsmul k w)) (rayCost s k+s) ∧
    Height.small (system T) (s+(rayCost s k+s)) p (add a (nsmul k w)) := by
  obtain ⟨z,_,eq,_,⟨v,len,path,tr⟩,run⟩ := short_positive R.data R.cos rfl R.bank R.run R.big
    R.path R.tr R.high (Nat.le_trans (ray_limit R) le)
  have e : z = add a (nsmul k w) := by
    funext j
    have := congrFun eq j
    simp only [Tail.shift,scaleEffect,intVec,addEffect,← Int.natCast_mul,add,nsmul] at this ⊢
    omega
  subst z
  have cost := Nat.add_le_add (ray_cost R k) R.length
  exact ⟨⟨v,Nat.le_trans len cost,path,tr⟩,small_up run (Nat.add_le_add_left cost _)⟩

theorem first_height (solve : Unary.Solver D d)
    (ex : ∃ n, Reach (system T) p (add a (nsmul n w)))
    (le : n ≤ k) (run : Height.small (system T) k p (add a (nsmul n w))) :
    let j := (Dimension.start solve ex).val
    j ≤ k ∧ Height.small (system T) k p (add a (nsmul j w)) := by
  let L := fun k => (List.range (k+1)).filter fun n =>
    query solve (Height.roots T k p) (add a (nsmul n w))
  have spec (k n) : n ∈ L k ↔ n ≤ k ∧ Height.small (system T) k p (add a (nsmul n w)) := by
    simp [Nat.lt_succ_iff,L,query_spec,Height.roots_spec]
  have mem := (spec k n).mpr ⟨le,run⟩
  obtain ⟨v,hv⟩ : ∃ v, (L k).head? = some v := by
    cases e : L k with
    | nil => rw [e] at mem; contradiction
    | cons x l => exact ⟨x,rfl⟩
  have hit : ∃ i, (L i).head?.isSome = true := ⟨k,by rw [hv]; rfl⟩
  obtain ⟨u,uk,hu⟩ := find_first (fun j => (L j).head?) hit 0 (by simp) hv
  obtain ⟨idx,tree⟩ := (spec u _).mp (List.mem_of_mem_head? hu)
  exact ⟨Nat.le_trans idx uk,small_up tree uk⟩

theorem start_linear (solve : Unary.Solver D d)
    (ex : ∃ n, Reach (system T) p (add a (nsmul n w))) (R : RayResource s sel T p H a w b) :
    let j := (Dimension.start solve ex).val
    j ≤ rayFactor s*(norm a+1) ∧
      Height.small (system T) (rayFactor s*(norm a+1)) p (add a (nsmul j w)) := by
  let k := rayLimit s*(norm a+1)
  have bound : rayCost s k ≤ rayCost s (rayLimit s)*(norm a+1) := by
    unfold rayCost k
    rw [Nat.mul_right_comm _ ((s+s+1)*s),Nat.add_mul _ _ (norm a+1),Nat.mul_assoc (s+s+1) (rayLimit s)]
    apply Nat.mul_le_mul_right; omega
  have aux : s ≤ s*(norm a+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h := (ray_run (Nat.le_refl k) R).2
  apply first_height solve ex (n := k)
  · unfold rayFactor k; rw [Nat.add_mul]; omega
  apply small_up h
  unfold rayFactor
  rw [Nat.add_mul,Nat.add_mul s,Nat.add_mul _ s (norm a+1)]
  omega
end AckermannBVASS.Joint.Effective.Geometric
