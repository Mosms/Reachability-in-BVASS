import CachedCost
namespace AckermannBVASS.Inventory
open Rows Siblings Trees LinearBVASS Joint.Effective.Geometric

theorem separated_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n m} {T : Table D d q} {H : Fin m → Effect d} {a : Fin q → Effect d}
      {sel : Fin n → Fin d} {P M b} (saved : Saved sel T M) (r : Ready sel T b H a P M)
      (F : Sets D d q),
      let solve := Family.solver (d := d) paths
      let l := Siblings.bound solve sel T b H a M
      ∀ (spec : ∀ p x, inside sel l x → ((F p).atVec x ↔ Reach (system T) p x)),
      TableSize s T → n ≤ s → l ≤ s → (∀ p, Width s (F p)) →
      (∀ p, Width s (previous P p)) → saved.entries.length ≤ s →
      (∀ u ∈ saved.entries, norm u.2 ≤ s) →
      FitsOutput solve (budget (max 2 D) k s) (noDirection solve saved r F spec) := by
  obtain ⟨i,f⟩ := lifts_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id boxSize := by unfold boxSize; elem_nat
  obtain ⟨j,g⟩ := y.plus error_elem
  refine ⟨i+j,?_⟩
  intro s d q n m T H a sel P M b saved r F solve l spec ht ns ls hf hp len sm
  let R := budget (max 2 D) (i+j) s
  have sr : s ≤ R := LinearBVASS.grow ..
  have big : boxSize s + errorWidth s ≤ R :=
    Nat.le_trans (g s) (mono (Nat.le_max_left ..) (Nat.le_add_left ..) (Nat.le_refl _))
  have eq : restrictList sel (noDirection solve saved r F spec).entries =
      (noDirection solve saved r F spec).marks := by
    change restrictList sel (lifts sel l F solve ++ saved.entries) = augment solve sel l F M
    rw [restrictList,List.map_append]
    exact congrArg (marks sel l F solve ++ ·) saved.spec
  apply cached_size eq
  · change (lifts sel l F solve ++ saved.entries).length ≤ R
    rw [List.length_append]
    apply Nat.le_trans _ (Nat.le_trans (Nat.le_add_right ..) big)
    apply Nat.add_le_add _ len
    apply Nat.le_trans (List.length_filterMap_le ..)
    rw [box_size]
    exact Nat.mul_le_mul ht.states (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ ls) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) ns))
  · intro z mem
    change z ∈ lifts sel l F solve ++ saved.entries at mem
    rcases List.mem_append.mp mem with a | a
    · exact Nat.le_trans (f sel ht.ambient ht.dim ns ls hf z a)
        (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
    exact Nat.le_trans (sm z a) sr
  intro p
  exact (error_size solve sel b (augment solve sel l F M) ht ns ls hp hf p).up
    (Nat.le_trans (Nat.le_add_left ..) big)
end AckermannBVASS.Inventory
