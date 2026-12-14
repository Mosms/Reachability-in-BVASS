import AckermannBVASS.PruningRecompute

namespace AckermannBVASS

theorem norm_covers (x : Vec d) (j : Fin d) : x j ≤ norm x := by
  unfold norm
  rw [RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _)]
  exact RecordTree.le_maximum (List.mem_ofFn.mpr ⟨j,rfl⟩)

/-- Appendix B pruning for finite-control labelled trees of arbitrary arity. -/
theorem pruning_bound : PruningBound := by
  intro d q S W pos negative t b valid rootCovers
  let B : PruneBounds := ⟨q,W,max 1 (norm b)⟩
  let M := max 2 (max q (max (norm b) W))
  let old := t.annotate B
  have good : RecordTree.LevelGood S B old := t.annotate_good B valid
  have unchanged : ∀ (a : PruneLabel d q) (cs ds : List (PruneLabel d q)),
      cs.map PruneLabel.key = ds.map PruneLabel.key →
        PruneLabel.Local S B a (cs.map PruneLabel.key) →
        PruneLabel.Local S B a (ds.map PruneLabel.key) := by
    intro a cs ds same rule
    exact same ▸ rule
  obtain ⟨pruned,pr,localGood,distinct⟩ := RecordTree.prune_distinct unchanged old good
  have proof := RecordTree.recompute_valid (B := B) rfl (S := S) negative pruned localGood distinct
  have rootKey := pr.key_eq
  have relation : t.Pruning pruned.recompute := by
    have h := pr.project (fun a _ => a.value)
      (fun a cs j => (a.rule.update j + (a.choice j : Int) +
        (sumList (cs.map (fun u => u.root.2)) j : Int)).toNat)
    change old.original.Pruning pruned.recompute at h
    rw [show old.original = t from t.annotate_original B] at h
    exact h
  have height : pruned.recompute.height ≤ B.threshold (d+1) := by
    unfold RecordTree.recompute
    rw [RecordTree.toRun_height]
    exact RecordTree.full_depth_bound localGood distinct rfl pos
  have positive : 1 ≤ B.demand := Nat.le_max_left ..
  have finalHeight : B.threshold (d+1) ≤ M ^ (12*2^d) := by
    have m : 2 ≤ M := Nat.le_max_left ..
    have qM : q ≤ M := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)
    have Wm : W ≤ M := Nat.le_trans (Nat.le_max_right ..)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    have bm : norm b ≤ M := Nat.le_trans (Nat.le_max_left ..)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    exact B.final_threshold_bound M d m qM Wm (Nat.max_le.mpr ⟨by omega,bm⟩) positive
  refine ⟨pruned.recompute,relation,proof.1,?_,Nat.le_trans height finalHeight⟩
  intro j
  cases h : pruned.label.marked j
  · have hmask := congrFun (congrArg (fun k : PruneKey d q => k.2.1) rootKey) j
    change old.label.marked j = pruned.label.marked j at hmask
    rw [h] at hmask
    have hval := congrFun (congrArg (fun k : PruneKey d q => k.2.2) rootKey) j
    change (if old.label.marked j then 0 else old.label.value j) =
      (if pruned.label.marked j then 0 else pruned.label.value j) at hval
    simp only [hmask,h,Bool.false_eq_true,ite_false] at hval
    have orig : old.label.value = t.root.2 := congrArg Prod.snd (t.annotate_root B)
    rw [proof.2.1 j h,← hval,orig]
    exact rootCovers j
  · have bB : b j ≤ B.demand := Nat.le_trans (norm_covers b j) (Nat.le_max_right ..)
    exact Nat.le_trans bB (Nat.le_trans (B.demand_le _) (proof.2.2 j h).2)

end AckermannBVASS
