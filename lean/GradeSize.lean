import DualCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank Scheme Eliminate

macro "elem_nat" : tactic =>
  `(tactic| repeat' first | assumption | apply LinearBVASS.fixed | apply Elementary.plus |
    apply Elementary.times | apply Elementary.power)

def dualInput (s : Nat) := s*2+(s*((s+1)^s))*4+6+(s*s+s*s)+((s*((s+1)^s))*2+1+s*s+s*s+1)+1

theorem row_bound : ∃ k, ∀ {s d} {V : OrdinaryVASS d}, d ≤ s → PlaneRank.size V ≤ s →
    ∀ h ∈ DualBasis.rows V.generators, ∀ j, (h.val j).natAbs ≤ budget 2 k s := by
  obtain ⟨i,g⟩ := DualBasis.minimal_size
  have x : Elementary id (fun t : Nat => t) := initial fun _ => Nat.le_refl _
  have a : Elementary id dualInput := by unfold dualInput; elem_nat
  obtain ⟨k,b⟩ := a
  refine ⟨k+i,?_⟩
  intro s d V l u h m j
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  unfold PlaneRank.size at u
  have st : V.states ≤ s := by omega
  have ew : V.states * UnaryPrune.W V ≤ s*s := Nat.mul_le_mul st (by omega)
  have c : V.shortCycles.length ≤ s*((s+1)^s) := Nat.le_trans (cycle_count V)
    (Nat.mul_le_mul st (Nat.le_trans (Nat.pow_le_pow_left (show V.edges.length+1 ≤ s+1 by omega) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) st)))
  have lim : dualInput s ≤ budget 2 k s := b s
  unfold dualInput at lim
  have t := g (s := budget 2 k s) (P := DualBasis.system V.generators) (by omega)
    ((DualBasis.system_size (generator_abs V)).up (by omega)) z.val z.property
  unfold budget; rw [iterate_add]
  have l₁ := t ((j.castAdd d).castAdd V.shortCycles.length)
  have l₂ := t ((j.natAdd d).castAdd V.shortCycles.length)
  dsimp only [DualBasis.row,signed,budget] at *
  omega

theorem tagged_size (V : OrdinaryVASS d) (row : Effect d) (S : Nat) :
    PlaneRank.size (V.gradeTagged row S) ≤ V.states*(2*S+1)+V.edges.length*((2*S+1)*(2*S+1))+
      (1+V.edges.length*((2*S+1)*(2*S+1))*UnaryPrune.W V) := by
  let A := V.gradeTagged row S
  have E : A.edges.length ≤ V.edges.length*((2*S+1)*(2*S+1)) := by
    apply flat_bound
    intro a
    apply Nat.le_trans (flat_bound _ _ (n := 2*S+1) ?_)
    · simp
    intro b
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_finRange ..))
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) E) (Nat.add_le_add_left ?_ 1)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ E)
  apply sum_map
  intro e m
  simp only [OrdinaryVASS.gradeTagged,List.mem_flatMap,List.mem_map] at m
  obtain ⟨a,g,_,_,_,_,rfl⟩ := m
  have ma : edgeMagnitude a.update ≤ (V.edges.map fun a => edgeMagnitude a.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨_,g,rfl⟩)
  exact Nat.le_trans ma (Nat.le_add_left ..)

theorem grade_abs {h a : Effect d} (u : ∀ j, (h j).natAbs ≤ b) (v : ∀ j, (a j).natAbs ≤ c) :
    (grade h a).natAbs ≤ d*(b*c) := by
  induction d with
  | zero => simp [grade,weightedEffect]
  | succ d ih =>
    have t := ih (fun j => u j.succ) (fun j => v j.succ)
    simp only [grade,weightedEffect,List.ofFn_succ,List.sum_cons,Nat.succ_mul] at t ⊢
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Nat.add_comm _ (b*c),Int.natAbs_mul,Nat.mul_comm (a 0).natAbs]
    exact Nat.add_le_add (Nat.mul_le_mul (u _) (v _)) t
end AckermannBVASS.Joint.Effective.Geometric

