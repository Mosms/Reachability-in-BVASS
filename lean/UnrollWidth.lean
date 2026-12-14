import RayBankCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

def linkSize (d : Nat) := 1+mergeSize (d+d+(d+d)) (d*2+2)+1

theorem link_width {F G : Form D (d+d)} (h : Width s F) (g : Width t G) :
    Width (s+t+linkSize d) (F.thenRel G) := by
  unfold Form.thenRel
  apply (h.join g (vector_size _ _) _).up
  unfold linkSize; omega

def unitWidth (q d s : Nat) := q+q+s+s+linkSize d+linkSize d

theorem exact_width {B A : Matrix D d q} (b : ∀ p r, Width s (B p r))
    (a : ∀ p r, Width s (A p r)) (n : Nat) (p r : Fin q) :
    Width (s+n*unitWidth q d s) (exactCount B A n p r) := by
  induction n generalizing p r with
  | zero => simpa [exactCount] using b p r
  | succ n ih =>
    rw [exactCount,Nat.succ_mul]
    apply Width.up (Width.union _ _ (s := q+(s+n*unitWidth q d s+s+linkSize d+s+linkSize d)) ?_)
    · rw [List.length_finRange]; unfold unitWidth; omega
    intro u _
    apply Width.up (Width.union _ _ (fun v _ => link_width (link_width (ih p u) (a u v)) (b v r)))
    simp

def unrollSize (q d s k : Nat) := k+1+(s+k*unitWidth q d s)

theorem unroll_width {B A : Matrix D d q} (b : ∀ p r, Width s (B p r))
    (a : ∀ p r, Width s (A p r)) (k : Nat) (p r : Fin q) :
    Width (unrollSize q d s k) (unroll B A k p r) := by
  unfold unroll unrollSize
  apply Width.up (Width.union _ _ (s := s+k*unitWidth q d s) ?_)
  · simp
  intro n h
  exact (exact_width b a n p r).up
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ (List.mem_range.mp h))) _)

theorem apply_width {B : Matrix D d q} {A : Sets D d q} (b : ∀ p r, Width s (B p r))
    (a : ∀ p, Width t (A p)) (r : Fin q) :
    Width (q+(t+s+postCost d)) (applyTo B A r) := by
  unfold applyTo
  apply Width.up (Width.union _ _ (fun p _ => (a p).post (b p r)))
  simp

theorem path_width {V : OrdinaryVASS d} (a : PlaneRank.size V ≤ s) (l : d ≤ D) (u : D ≤ s)
    (p r : Fin V.states) : Width (1+s+s) (path V p r l) := by
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro c h
  obtain rfl := List.mem_singleton.mp h
  refine ⟨?_,show 1 ≤ _ by omega,show d+d ≤ _ by omega,by omega,
    show 1 ≤ _ by omega,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  intro t m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨l,Nat.le_trans a (by omega)⟩
end AckermannBVASS.Joint.Effective.Geometric
