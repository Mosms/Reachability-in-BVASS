import ActivationCost
import RepresentativeCost
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Trees LinearBVASS Joint.Effective.Geometric

theorem loop_length (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (k : Nat) (L M : List (Mark q n)) :
    (loop solve sel T b k L M).length ≤ L.length + M.length := by
  induction k generalizing L M with
  | zero => exact Nat.le_add_left ..
  | succ k ih =>
    rw [loop]
    split
    · exact Nat.le_add_left ..
    apply Nat.le_trans (ih ..)
    rw [List.length_append]
    have := split_length L (active solve sel T b M)
    omega

def boxSize (s : Nat) := s*(s+1)^s+s

theorem interior_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), TableSize s T → n ≤ s →
      let H := (data T paths g o).H
      ∀ (N : Residue.Network T H) (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin (d+1)) {x}, Directions.choose sel H = some x →
        let solve := Family.solver (d := d+1) paths
        let b := project sel (Directions.demand solve N tour pos)
        ∀ {P M} (low : Reindex.Engine D d) (j : Fin n) (saved : Saved sel T M)
          (r : Ready sel T b H N.base P M) (cone : Cone sel T b H (Directions.vector H x)),
        let out := interior solve low j saved r cone bin
        (∀ p i, (N.base p i).natAbs ≤ s) → Siblings.bound solve sel T b H N.base M ≤ s →
        out.entries.length ≤ s → (∀ u ∈ out.entries, norm u.2 ≤ s) →
        let R := budget (max 2 D) k s
        out.marks.length ≤ R ∧ (out.lifts solve).length ≤ R ∧
          BoundedLifts sel (withLeaves T out.entries) out.marks R ∧
          ∀ u ∈ out.lifts solve, norm u.2 ≤ R := by
  obtain ⟨i,f⟩ := activation_cost h
  obtain ⟨j,z⟩ := retrieve_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id boxSize := by unfold boxSize; elem_nat
  obtain ⟨p,v⟩ := y
  refine ⟨p+i+j,?_⟩
  intro s d q n T g o bin a ns H N tour pos sel u e solve b P M low idx saved r cone out
    base region len normC R
  let l := Siblings.bound solve sel T b H N.base M
  let L := candidates q n l (fun y => Cosets.eligible sel H N.base y.1 y.2)
  have eq : out.marks = loop solve sel T b (q*(l+1)^n) L (restrictList sel out.entries) :=
    interior_form solve low idx saved r cone bin
  have steps : q*(l+1)^n ≤ s*(s+1)^s := Nat.mul_le_mul a.states
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ region) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) ns))
  have count : L.length ≤ q*(l+1)^n :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (box_size ..))
  let B := budget (max 2 D) p s
  have lim : s*(s+1)^s+s ≤ B := Nat.le_trans (v s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sb : s ≤ B := by omega
  have m : out.marks.length ≤ B := by
    rw [eq]
    apply Nat.le_trans (loop_length ..)
    rw [restrictList,List.length_map]; omega
  have good (v) (t : v ∈ L) : norm v.2 ≤ B ∧ Cosets.eligible sel H N.base v.1 v.2 = true := by
    obtain ⟨w,y⟩ := List.mem_filter.mp t
    exact ⟨Joint.norm_upper _ (fun j => Nat.le_trans ((box_mem ..).mp w j)
      (Nat.le_trans region sb)),y⟩
  let A := budget (max 2 D) i B
  have ba : B ≤ A := LinearBVASS.grow ..
  have ar : A ≤ R := by
    have w : A = budget (max 2 D) (p+i) s := by unfold A B budget; rw [iterate_add]
    rw [w]; exact mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have run : BoundedLifts sel (withLeaves T out.entries) out.marks A := by
    rw [eq]
    exact f g o (a.up sb) (Nat.le_trans ns sb) bin N tour pos sel e out.entries L _ r.charge
      (fun p i => Nat.le_trans (base p i) sb) (Nat.le_trans len sb) out.valid
      (fun v t => Nat.le_trans (normC v t) sb) (by omega) good (by omega)
  have l₁ := Nat.le_trans m (Nat.le_trans ba ar)
  refine ⟨l₁,?_,run.up ar,?_⟩
  · rw [Output.lifts,List.length_map,List.length_attach]
    exact Nat.le_trans (List.length_filter_le ..) l₁
  have sa := Nat.le_trans sb ba
  intro v t
  apply Nat.le_trans (z out (a.up sa) (Nat.le_trans ns sa) (Nat.le_trans len sa)
    (fun v h => Nat.le_trans (normC v h) sa) run v t)
  unfold R A B budget; simp only [iterate_add]; exact Nat.le_refl _
end AckermannBVASS.Inventory
