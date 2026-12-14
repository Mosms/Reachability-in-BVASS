import SparseWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r : Fin q} {x y : Vec d} {a b : Effect d}
open Spine Relations Invariant Scheme
variable {U : Unary.Input D d q}
open Trees
variable {W K : Nat}

def waves (T : Table D d q) (A : Sets D d q) (W K : Nat) (le : d ≤ D) : Nat → Sets D d q
  | 0 => Rows.seed T A
  | n+1 =>
    let F := waves T A W K le n
    applyTo (sparsePaths (extendRows T id F) W K le) F

def waveRate (s : Nat) := s+(1+sparseCost (extensionSize s) 1*extensionSize s+postCost s)+1

theorem wave_size {t : Nat} (a : TableSize s T) {F : Sets D d q} (g : ∀ p, Width t (F p))
    (w : W ≤ s) (k : K ≤ s) (pos : 0 < t) :
    SparseSize (extensionSize s) (extensionSize s*t) (extendRows T id F) W K := by
  obtain ⟨l,r⟩ := table_rows a
  have big : s ≤ extensionSize s := by unfold extensionSize; omega
  refine ⟨Nat.le_trans a.ambient big,Nat.le_trans a.dim big,Nat.le_trans a.states big,
    Nat.le_trans w big,Nat.le_trans k big,?_,?_,?_⟩
  · rw [extendRows,List.length_append]
    have len : (List.finRange q).length ≤ s := by rw [List.length_finRange]; exact a.states
    apply Nat.le_trans (Nat.add_le_add l.len (Nat.le_trans (PlaneRank.flat_bound _ _
      (n := s*(s*(s+s))) (fun i => by rw [List.length_map]; exact (r i).len))
      (Nat.mul_le_mul_right _ len)))
    unfold extensionSize; omega
  · intro u mem j
    rcases List.mem_append.mp mem with m | m
    · exact Nat.le_trans (l.update u m j) big
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans ((r i).update u h j) big
  intro z mem
  rcases List.mem_append.mp mem with m | m
  · exact (l.label z m).up (Nat.le_trans big (charge_one pos))
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  apply (((r i).label u h).post ((g i).action (a := fun _ => 0) (s := 0)
    (fun _ => Nat.le_refl 0))).up
  have := a.ambient
  have := a.dim
  have one : 1 ≤ s := by have := a.states; have := i.isLt; omega
  apply Nat.le_trans (m := s+(t+actionCost s s 0)+postCost s)
  · unfold postCost actionCost mergeSize; width_mono
  apply Nat.le_trans _ (Nat.mul_le_mul_right t (Nat.le_add_left ..))
  exact charge_add (charge_add (charge_one pos)
    (charge_add (Nat.le_mul_of_pos_left t one) (charge_one pos))) (charge_one pos)

theorem wave_width (a : TableSize s T) {A : Sets D d q} (g : ∀ p, Width s (A p))
    (w : W ≤ s) (k : K ≤ s) (le : d ≤ D) (n : Nat) (p : Fin q) :
    Width (waveRate s ^ n * (leafWidth s+1)) (waves T A W K le n p) := by
  induction n generalizing p with
  | zero =>
    simpa [waves] using (seed_width a g p).up (Nat.le_succ _)
  | succ n ih =>
    let t := waveRate s ^ n * (leafWidth s+1)
    have pos : 0 < t := Nat.mul_pos (Nat.pow_pos (Nat.succ_pos _)) (Nat.succ_pos _)
    have ep : 0 < extensionSize s := by unfold extensionSize; omega
    have b := wave_size a ih w k pos
    have cost (i j) := (sparse_width b le i j).up
      (sparse_linear (extensionSize s) (extensionSize s*t) (Nat.mul_pos ep pos))
    rw [waves,Nat.pow_succ,Nat.mul_comm _ (waveRate s),Nat.mul_assoc]
    apply (apply_width cost ih p).up
    have := a.dim
    have pc : postCost d ≤ postCost s := by unfold postCost mergeSize; width_mono
    apply Nat.le_trans _ (Nat.mul_le_mul_right t (Nat.le_succ _))
    apply charge_add (Nat.le_trans a.states (charge_one pos))
    apply charge_add _ (Nat.le_trans pc (charge_one pos))
    apply charge_add (Nat.le_of_eq (Nat.one_mul _).symm)
    exact Nat.le_of_eq (Nat.mul_assoc ..).symm

end AckermannBVASS.Joint.Effective.Geometric
