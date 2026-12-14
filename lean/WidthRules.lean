import JoinSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme Invariant Relations Rows Trees

theorem point_size (v : Vec d) (le : norm v ≤ s) : Width (D+d*2+1+s) (point D v) := by
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro c m
  obtain rfl := List.mem_singleton.mp m
  refine ⟨fun _ e => False.elim (List.not_mem_nil e),Nat.zero_le _,show d ≤ _ by omega,by omega,
    Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  dsimp only [zeros]
  apply allOk
  intro j _
  have a : SmallTerm s (.const d (-(v j : Int))) :=
    ⟨by simpa [AffineTerm.const] using Nat.le_trans (norm_covers _ j) le,fun _ => Nat.zero_le _⟩
  exact ((coord_term j).addTerms a).up (by omega)

theorem trivial_size (D d : Nat) : Width (D+d+1) (Form.trivial D d) := by
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro c m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨fun _ e => False.elim (List.not_mem_nil e),Nat.zero_le _,show d ≤ _ by omega,by omega,
    show 1 ≤ _ by omega,Nat.zero_le _,fun _ => Nat.zero_le _⟩

theorem vector_size (f g : Fin d → Fin n) : Sized (d*2+2) (Presburger.vectorEq f g) := by
  have h : Presburger.vectorEq f g = zeros (fun j => coordinateDiff (f j) (g j)) := rfl
  rw [h]
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros
  apply allOk
  intro i _
  exact ((coord_term (f i)).addTerms (coord_term (g i)).neg).up (by omega)

def actionCost (D d s : Nat) := D+(d+d)+1+1+mergeSize (d+d+d) (d*2+3+s)+1
def postCost (d : Nat) := 1+mergeSize (d+(d+d)) (d*2+2)+1

theorem Width.action {F : Form D d} (h : Width t F) {a : Effect d}
    (le : ∀ j, (a j).natAbs ≤ s) :
    Width (t+actionCost D d s) (F.action a) := by
  unfold Form.action
  apply Width.up ((trivial_size D (d+d)).join h (b := d*2+3+s) ?_ _)
  · unfold actionCost; omega
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros; apply allOk; intro j _
  have u : SmallTerm s (.const (d+d+d) (-a j)) :=
    ⟨by simpa [AffineTerm.const] using le j,fun _ => Nat.zero_le _⟩
  exact ((((coord_term ((j.natAdd d).castAdd d)).addTerms
    (coord_term ((j.castAdd d).castAdd d)).neg).addTerms
    (coord_term (j.natAdd (d+d))).neg).addTerms u).up (by omega)

theorem Width.post {F : Form D d} {G : Form D (d+d)} (h : Width s F) (g : Width t G) :
    Width (s+t+postCost d) (F.post G) := by
  unfold Form.post
  apply (h.join g (vector_size _ _) _).up
  unfold postCost; omega

theorem children_size {F : Sets D d q} (h : ∀ p, Width t (F p)) (L : List (Fin q)) :
    Width (D+d*2+1+L.length*(t+actionCost D d 0+postCost d)) (Height.children F L) := by
  induction L with
  | nil =>
    rw [Height.children,List.length_nil,Nat.zero_mul]
    exact point_size _ (norm_upper _ (fun _ => Nat.le_refl 0))
  | cons p L ih =>
    rw [Height.children,List.length_cons,Nat.succ_mul]
    apply ((h p).post (ih.action (a := fun _ => 0) (s := 0) (fun _ => Nat.le_refl 0))).up
    omega

structure TableSize (s : Nat) (T : Table D d q) : Prop where
  dim : d ≤ s
  ambient : D ≤ s
  states : q ≤ s
  rows : T.length ≤ s
  arity : ∀ t ∈ T, t.1.children.length ≤ s
  updates : ∀ t ∈ T, ∀ j, (t.1.update j).natAbs ≤ s
  labels : ∀ t ∈ T, Width s t.2

def stepWidth (D d s : Nat) :=
  s+(D+d*2+1+s*(actionCost D d 0+postCost d)+(s+actionCost D d s)+postCost d)+1

theorem roots_width {T : Table D d q} (h : TableSize s T) (l : Nat) (p : Fin q) :
    Width ((stepWidth D d s+s+1)^(l+1)) (Height.roots T l p) := by
  induction l generalizing p with
  | zero =>
    rw [Height.roots]
    exact ⟨Nat.zero_le _,fun _ m => False.elim (List.not_mem_nil m)⟩
  | succ l ih =>
    let u := (stepWidth D d s+s+1)^(l+1)
    let c := D+d*2+1+s*(u+actionCost D d 0+postCost d)+(s+actionCost D d s)+postCost d
    rw [Height.roots]
    apply Width.up (Width.union _ _ (s := c) ?_)
    · have r := Nat.le_trans (List.length_filter_le (fun t => t.1.target == p) T) h.rows
      have z : 1 ≤ u := Nat.pow_pos (Nat.succ_pos _)
      have a := Nat.mul_le_mul_left (stepWidth D d s) z
      rw [Nat.mul_one] at a
      rw [Nat.pow_succ,Nat.mul_comm _ (_+1),Nat.succ_mul,Nat.add_mul]
      change _ + c ≤ stepWidth D d s * u+s*u+u
      unfold c; rw [Nat.add_assoc u,Nat.mul_add]
      unfold stepWidth at a ⊢; omega
    intro t m
    have v := (List.mem_filter.mp m).1
    have g := children_size ih t.1.children
    exact (g.post ((h.labels t v).action (h.updates t v))).up
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (h.arity t v)) _) _) _)
end AckermannBVASS.Joint.Effective.Geometric
