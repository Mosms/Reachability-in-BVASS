import UnaryWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

variable {T : Table D d q}

def leafWidth (s : Nat) := 2+s+(s+(s+s*2+1+0+(s+actionCost s s s)+postCost s))
def pairWidth (s : Nat) := s+s+(s+actionCost s s s)
def stageWidth (s : Nat) := 2+s+s+actionCost s s 0+postCost s+pairWidth s+postCost s
def lump (s : Nat) := leafWidth s+stageWidth s+s+s+postCost s

theorem seed_width (a : TableSize s T) {A : Sets D d q} (h : ∀ p, Width s (A p)) (r : Fin q) :
    Width (leafWidth s) (Rows.seed T A r) := by
  have u := a.dim
  have v := a.ambient
  let B := s+(s+s*2+1+0+(s+actionCost s s s)+postCost s)
  unfold Rows.seed
  apply Width.up (Width.union _ _ (s := s+B) ?_)
  · simp only [List.length_cons,List.length_nil,leafWidth,B]; omega
  intro F m
  rcases List.mem_cons.mp m with e | e
  · subst F; exact (h r).up (Nat.le_add_right ..)
  obtain rfl := List.mem_singleton.mp e
  apply Width.up _ (Nat.le_add_left B s)
  apply Width.up (Width.union _ _ (s := s+s*2+1+0+(s+actionCost s s s)+postCost s) ?_)
  · exact Nat.add_le_add_right (Nat.le_trans (List.length_filter_le ..) a.rows) _
  intro z m
  have t := (List.mem_filter.mp m).1
  apply ((point_size (D := D) (zero d) (Joint.norm_upper _ (fun _ => Nat.le_refl 0))).post
    ((a.labels z t).action (a.updates z t))).up
  unfold postCost actionCost mergeSize; width_mono

theorem pairs_width (a : TableSize s T) (i p r : Fin q) :
    Width (pairWidth s) (pairs T i p r) := by
  have u := a.dim
  have v := a.ambient
  unfold pairs
  apply Width.up (Width.union _ _ (s := s+actionCost s s s) ?_)
  · rw [List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.le_trans (List.length_filter_le ..) a.rows)
      (Nat.le_trans (List.length_filter_le ..) a.rows)) _
  intro z m
  have t : z ∈ T := by rcases List.mem_append.mp m with h | h <;> exact (List.mem_filter.mp h).1
  apply ((a.labels z t).action (a.updates z t)).up
  unfold actionCost mergeSize; width_mono

theorem pair_width (a : TableSize s T) {F : Sets D d q} (h : ∀ p, Width t (F p)) (r : Fin q) :
    Width (2*t+stageWidth s) (SideLayers.pair T F r) := by
  let M := t+(t+actionCost D d 0)+postCost d+pairWidth s+postCost d
  have u := a.dim
  have v := a.ambient
  have ql := a.states
  have ac : actionCost D d 0 ≤ actionCost s s 0 := by unfold actionCost mergeSize; width_mono
  have pc : postCost d ≤ postCost s := by unfold postCost mergeSize; width_mono
  unfold SideLayers.pair
  apply Width.up (Width.union _ _ (s := q+M) ?_)
  · rw [List.length_finRange]; unfold stageWidth M; omega
  intro i _
  apply Width.up (Width.union _ _ (s := M) ?_)
  · simp
  intro p _
  exact ((h p).post ((h i).action (a := fun _ => 0) (s := 0) (fun _ => Nat.le_refl 0))).post
    (pairs_width a i p r)

theorem layers_width (a : TableSize s T) {solve : Unary.Solver D d} {le : d ≤ D}
    (u : ∀ p r, Width s (Unary.compile solve (singles T) le p r))
    {A : Sets D d q} (h : ∀ p, Width s (A p)) (n : Nat) (p : Fin q) :
    Width (3^(n+1)*(lump s+2)) (SideLayers.layer T solve le A n p) := by
  have d₀ := a.dim
  have q₀ := a.states
  have pc : postCost d ≤ postCost s := by unfold postCost mergeSize; width_mono
  induction n generalizing p with
  | zero =>
    exact (apply_width u (seed_width a h) p).up (by unfold lump; change _ ≤ 3 * (_+2); omega)
  | succ n ih =>
    let t := 3^(n+1)*(lump s+2)
    have big : lump s+2 ≤ t := Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
    rw [SideLayers.layer]
    apply Width.up (apply_width u (t := 2+(2*t+stageWidth s)) ?_ p)
    · rw [Nat.pow_succ, Nat.mul_comm _ 3, Nat.mul_assoc]
      change _ ≤ 3*t
      unfold lump at big; omega
    intro r
    apply Width.union [true,false] (s := 2*t+stageWidth s)
    intro i _
    cases i
    · exact pair_width a ih r
    exact (ih r).up (by change t ≤ _; omega)
end AckermannBVASS.Joint.Effective.Geometric
