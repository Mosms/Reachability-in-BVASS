import WidthInduction
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS Rank

variable {T : Table D d q} {Z : Fin q → Vec d → Prop}
variable {C : Rank.Palette (grammar (system T) Z) m}

theorem side_size (a : TableSize s T) (f : Fin m → Fin q) (ms : m ≤ s) {F : Fin m → Form D d} (g : ∀ p, Width s (F p)) :
    UnaryRows (extensionSize s) (extendRows T f F) := by
  obtain ⟨l,r⟩ := table_rows a
  have big : s ≤ extensionSize s := by unfold extensionSize; omega
  have pos : 0 < extensionSize s := by unfold extensionSize; omega
  constructor
  · apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos pos (Nat.add_pos_left pos _)))
    rw [extendRows,List.length_append]
    have len : (List.finRange m).length ≤ s := by rw [List.length_finRange]; exact ms
    apply Nat.le_trans (Nat.add_le_add l.len (Nat.le_trans (PlaneRank.flat_bound _ _
      (n := s*(s*(s+s))) (fun i => by rw [List.length_map]; exact (r (f i)).len))
      (Nat.mul_le_mul_right _ len)))
    unfold extensionSize; omega
  · intro t mem j
    rcases List.mem_append.mp mem with m | m
    · exact Nat.le_trans (l.update t m j) big
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans ((r (f i)).update u h j) big
  intro t mem
  rcases List.mem_append.mp mem with m | m
  · exact (l.label t m).up big
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  apply (((r (f i)).label u h).post ((g i).action (a := fun _ => 0) (s := 0)
    (fun _ => Nat.le_refl 0))).up
  have := a.ambient
  have := a.dim
  apply Nat.le_trans _ (Nat.le_add_left ..)
  unfold postCost actionCost mergeSize; width_mono


def spare (s : Nat) := 1+s+actionCost s s 0+pairWidth s+linkSize s+postCost s

theorem tree_width (a : TableSize s T) (ms : m ≤ s) (ls : Rank.limit C ≤ s)
    {B : Matrix D d q} {I J : Sets D d q} (b : ∀ p r, Width s (B p r))
    (u : ∀ p, Width s (I p)) (v : ∀ p, Width s (J p)) (n : Nat) (p : Fin q) :
    Width ((12+s*15)^n * spare s) (layers C (pairs T) B I J n p) := by
  have dim := a.dim
  have amb := a.ambient
  have pc : postCost d ≤ postCost s := by unfold postCost mergeSize; width_mono
  have lc : linkSize d ≤ linkSize s := by unfold linkSize mergeSize; width_mono
  have ac : actionCost D d 0 ≤ actionCost s s 0 := by unfold actionCost mergeSize; width_mono
  induction n generalizing p with
  | zero => rw [layers,Nat.pow_zero,Nat.one_mul]; exact (v p).up (by unfold spare; omega)
  | succ n ih =>
    let t := (12+s*15)^n * spare s
    have big : spare s ≤ t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))
    unfold spare at big
    have qs := a.states
    have act : ∀ i j, Width (5*t) (actions C (pairs T) (layers C (pairs T) B I J n) i j) := by
      intro i j
      unfold actions
      apply Width.up (Width.union _ _ (s := 4*t) ?_)
      · rw [List.length_finRange]; omega
      intro z _
      apply Width.up (link_width ((ih (C z).state).action (a := fun _ => 0) (s := 0)
        (fun _ => Nat.le_refl 0)) (pairs_width a _ _ _))
      change t + _ + _ + _ ≤ _
      omega
    rw [layers,Nat.pow_succ,Nat.mul_comm _ (12+s*15), Nat.mul_assoc]
    apply Width.up (apply_width (unroll_width (fun i j => (b i j).up (show s ≤ 5*t by omega))
      act (Rank.limit C)) u p)
    have aux : unitWidth q d (5*t) ≤ 15*t := by unfold unitWidth; omega
    have := Nat.mul_le_mul ls aux
    unfold unrollSize
    change _ ≤ (12+s*15)*t
    rw [Nat.add_mul,Nat.mul_assoc s]
    omega
end AckermannBVASS.Joint.Effective.Geometric
