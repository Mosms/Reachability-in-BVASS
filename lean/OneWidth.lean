import LayerWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

def oneSize (s : Nat) := 3^(s*(s*s+1)^s+1+1)*(lump s+2)

theorem one_elem : Elementary id oneSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold oneSize lump leafWidth stageWidth pairWidth postCost actionCost mergeSize
  elem_nat

theorem one_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (bin : Rank.Binary (system T)) (strong : Dimension.Strong T)
      (live : Restrict.SideLeaves T) (cof : ∀ p, Cofinal (system T) p)
      (pair : ∃ p, Residue.side T p) (rank : Dimension.Bound T 1), TableSize s T →
      ∀ p, Width (budget (max 2 D) k s)
        ((SideLayers.one (Family.solver paths) le T bin strong live cof pair rank).form p) := by
  obtain ⟨i,f⟩ := SideLayers.bank_cost h
  obtain ⟨j,g⟩ := unary_width h
  obtain ⟨k,w⟩ := one_elem
  refine ⟨i+j+k,?_⟩
  intro s d q T le bin strong live cof pair rank a p
  let B := budget (max 2 D) (i+j) s
  let solve := Family.solver (d := d+1) paths
  let F := SideLayers.bank solve 0 strong rank bin cof
  let A := fun p => (F p).form
  let M := ((List.finRange q).map fun p => (F p).bound).sum
  have sb : s ≤ B := LinearBVASS.grow ..
  have inc : budget (max 2 D) i s ≤ B := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have small (p) : (F p).bound ≤ B ∧ Width B (A p) :=
    let t := f 0 strong rank bin cof p a
    ⟨Nat.le_trans t.1 inc,t.2.up inc⟩
  have u (p r) : Width B (Unary.compile solve (singles T) le p r) :=
    (g (table_rows a).1 le a.ambient a.states p r).up
      (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
  have ql := Nat.le_trans a.states sb
  have ml : M ≤ B*B := by
    apply Nat.le_trans (PlaneRank.sum_map _ _ (fun p _ => (small p).1))
    rw [List.length_finRange]; exact Nat.mul_le_mul_right _ ql
  have steps : (Siblings.box q (d+1) M).length ≤ B*(B*B+1)^B := by
    rw [Siblings.box_size]
    exact Nat.mul_le_mul ql (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ ml) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_trans a.dim sb)))
  apply (layers_width (a.up sb) u (fun p => (small p).2) ((Siblings.box q (d+1) M).length+1) p).up
  apply Nat.le_trans _ (show oneSize B ≤ budget (max 2 D) (i+j+k) s by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (w B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.succ_le_succ steps)))
end AckermannBVASS.Joint.Effective.Geometric
