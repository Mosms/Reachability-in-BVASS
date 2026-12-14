import PartCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

variable {solve : Unary.Solver D d} {C : Dimension.Core T r H}
  {L₀ : LinearChart d}

def driftRate (s u : Nat) := 1+(u+2)*s
def envelope (s u : Nat) := driftRate s u ^ s * (s+1)
def splitCount (s u : Nat) := s*(u*envelope s u+2)+1

theorem next_base {V : LinearChart d} (m : V ∈ LinearChart.shallow n L₀.1 L₀.2)
    (linear : n ≤ u*(norm L₀.1+1)+2) (small : ∀ y ∈ L₀.2, norm y ≤ s) :
    norm V.1+1 ≤ driftRate s u*(norm L₀.1+1) := by
  obtain ⟨_,p,h,j,lt,e⟩ := shallow_step m
  have le : j ≤ (u+2)*(norm L₀.1+1) := by rw [Nat.add_mul]; omega
  have point (i : Fin d) : V.1 i ≤ norm L₀.1 + (u+2)*(norm L₀.1+1)*s := by
    rw [e]
    exact Nat.add_le_add (norm_covers _ _) (Nat.mul_le_mul le (Nat.le_trans (norm_covers p i) (small p h)))
  have := norm_upper _ point
  rw [driftRate,Nat.add_mul,Nat.one_mul,Nat.mul_right_comm (u+2) s]
  omega

theorem subdivisions (dim : d ≤ s) (dual : DualSize s H)
    (start : StartBound s u C solve p) (ok : Dimension.Fits C solve p L₀)
    (n k : Nat) (len : L₀.2.length ≤ n) (limit : k+n ≤ s)
    (small : ∀ y ∈ L₀.2, norm y ≤ s) (size : norm L₀.1+1 ≤ driftRate s u ^ k * (s+1)) :
    let V := (subdivide L₀ ok).val
    V.length ≤ splitCount s u ^ (n+1) ∧
    ∀ z ∈ V, PartBound (C := C) (solve := solve) (p := p) (partSize s u (envelope s u)) z := by
  induction n using Nat.strongRecOn generalizing L₀ k with
  | ind n ih =>
    have bound : norm L₀.1+1 ≤ envelope s u := Nat.le_trans size
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold driftRate; omega) (by omega)))
    obtain ⟨part,idx⟩ := choice_bound dim dual start ok (by omega) small bound
    let N := (choosePart ok).2.val
    let L := LinearChart.shallow N L₀.1 L₀.2
    let recs := fun a : {U // U ∈ L} =>
      (subdivide a.val (fun x hx => ok _ ((LinearChart.shallow_correct _ _ _ a.property).2 x hx))).val
    have pos : 0 < splitCount s u := Nat.succ_pos _
    have sub (a : {U // U ∈ L}) : (recs a).length ≤ splitCount s u ^ n ∧
        ∀ z ∈ recs a, PartBound (C := C) (solve := solve) (p := p) (partSize s u (envelope s u)) z := by
      have lt := (LinearChart.shallow_correct _ _ _ a.property).1
      have num : a.val.2.length < n := Nat.lt_of_lt_of_le lt len
      have step : norm a.val.1+1 ≤ driftRate s u ^ (k+1) * (s+1) := by
        rw [Nat.pow_succ,Nat.mul_comm _ (driftRate s u),Nat.mul_assoc]
        exact Nat.le_trans (next_base a.property idx small) (Nat.mul_le_mul_left _ size)
      have h := ih _ num (fun x hx => ok _ ((LinearChart.shallow_correct _ _ _ a.property).2 x hx))
        (k+1) (Nat.le_refl _) (by omega) (fun y m => small y ((shallow_step a.property).1 m)) step
      exact ⟨Nat.le_trans h.1 (Nat.pow_le_pow_right pos num),h.2⟩
    rw [subdivide]
    change (L.attach.flatMap recs).length+1 ≤ _ ∧ ∀ z ∈ (choosePart ok).1 :: L.attach.flatMap recs, _
    constructor
    · have l := PlaneRank.flat_bound L.attach recs (n := splitCount s u ^ n) (fun a => (sub a).1)
      rw [List.length_attach,show L.length = L₀.2.length*N from shallow_len ..] at l
      have t : L₀.2.length*N ≤ s*(u*envelope s u+2) :=
        Nat.mul_le_mul (by omega) (Nat.le_trans idx (Nat.add_le_add_right (Nat.mul_le_mul_left _ bound) _))
      have z := Nat.le_trans l (Nat.mul_le_mul_right (splitCount s u ^ n) t)
      rw [Nat.pow_succ,Nat.mul_comm _ (splitCount s u)]
      exact Nat.le_trans (Nat.add_le_add z (Nat.pow_pos pos (n := n))) (Nat.le_of_eq (Nat.succ_mul ..).symm)
    intro z m
    rcases List.mem_cons.mp m with rfl | m
    · exact part
    obtain ⟨a,_,e⟩ := List.mem_flatMap.mp m
    exact (sub a).2 z e
end AckermannBVASS.Joint.Effective.Geometric
