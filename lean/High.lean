import AckermannBVASS.PruningBound

import AckermannBVASS.TreeProjection

namespace AckermannBVASS

inductive High {d : Nat} {Q : Type} (j : Fin d) (H : Nat) : Tree d Q → Prop
  | here : H ≤ t.root.2 j → High j H t
  | child : u ∈ ts → High j H u → High j H (.node τ z x ts)

theorem High.mark {t : Tree d (Fin q)} {S : System (Fin q) d}
    {B : PruneBounds} (large : High j H t) (ok : t.Valid S)
    (lim : B.threshold (d+1) ≤ H) : (t.annotate B).label.marked j = true := by
  induction large with
  | @here t h =>
    have good := t.annotate_good B ok
    let a := (t.annotate B).label
    have bounded : PruneLabel.Bounded B a := by
      unfold RecordTree.LevelGood at good
      unfold a
      generalize t.annotate B = r at *
      cases r with
      | node l cs =>
        rw [RecordTree.Good] at good
        exact good.1.2.2.1
    obtain ⟨cs,len,mem,small⟩ := bounded
    change a.marked j = true
    cases eq : a.marked j with
    | true => rfl
    | false =>
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((mem j).mpr eq)
      have low := small i hi
      rw [he] at low
      have val : a.value = t.root.2 := congrArg Prod.snd (t.annotate_root B)
      rw [val] at low
      have sz := a.marked.level_le_dimension
      have cmp := B.threshold_mono (show cs.length-i ≤ d+1 by omega)
      omega
  | @child ts u τ z x mem _ ih =>
    have child := ih (Tree.valid_child ok mem) 
    have good := (Tree.node τ z x ts).annotate_good B ok
    unfold RecordTree.LevelGood at good
    rw [Tree.annotate, RecordTree.Good] at good
    rw [Tree.annotate]
    apply PruneLabel.child_included good.1 _ j child
    exact List.mem_map.mpr ⟨u.annotate B,List.mem_map.mpr
      ⟨⟨u,mem⟩,List.mem_attach _ _,rfl⟩,rfl⟩

def cutoff (d q W b : Nat) := (max 2 (max q (max b W))) ^ (12*2^d)

theorem simultaneous_pruning {S : System (Fin q) d} {W b : Nat}
    (pos : 1 ≤ W) (negative : maxNegative (S := S) W)
    {t : Tree d (Fin q)} (valid : t.Valid S)
    (large : ∀ j, High j (cutoff d q W b) t) :
    ∃ u, t.Pruning u ∧ u.Valid S ∧ (∀ j, b ≤ u.root.2 j) ∧
      u.height ≤ cutoff d q W b := by
  let B : PruneBounds := ⟨q,W,max 1 b⟩
  let M := max 2 (max q (max b W))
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
    have bm : b ≤ M := Nat.le_trans (Nat.le_max_left ..)
      (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..))
    exact B.final_threshold_bound M d m qM Wm (Nat.max_le.mpr ⟨by omega,bm⟩) positive
  refine ⟨pruned.recompute,relation,proof.1,?_,Nat.le_trans height finalHeight⟩
  intro j
  have mark := (large j).mark (B := B) valid finalHeight
  have eq := congrFun (congrArg (fun k : PruneKey d q => k.2.1) rootKey) j
  have hm : pruned.label.marked j = true := eq.symm.trans mark
  exact Nat.le_trans (Nat.le_max_right 1 b)
    (Nat.le_trans (B.demand_le _) (proof.2.2 j hm).2)

theorem cap_of_not_high {t : Tree d Q} (h : ¬ High j H t) : t.Capped j (H-1) := by
  cases t with
  | node τ z x ts =>
    rw [Tree.Capped]
    constructor
    · have lt : ¬ H ≤ x j := fun le => h (.here le)
      omega
    · intro u mem
      exact cap_of_not_high (fun high => h (.child mem high))
termination_by t.weight
decreasing_by subst t; exact Tree.child_size_lt ‹_ ∈ _›

theorem Tree.Pruning.state {t u : Tree d Q} (pr : t.Pruning u) : t.root.1 = u.root.1 := by
  refine Tree.Pruning.rec (motive_1 := fun v w _ => v.root.1 = w.root.1)
    (motive_2 := fun _ _ _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial) pr
  · intros; rfl
  · intro v t u _ eq _ ih
    exact eq.symm.trans ih

theorem projection_of_failed_cover {rs : List (LabelledRule (Fin q) (d+1))}
    {W b : Nat} (pos : 1 ≤ W) (negative : maxNegative (S := labelledSystem rs) W)
    {p : Fin q} (fail : ∀ x, Reach (labelledSystem rs) p x → ¬ ∀ j, b ≤ x j)
    (x : Vec (d+1)) :
    Reach (labelledSystem rs) p x ↔
    ∃ j, let B := cutoff (d+1) q W b - 1
         x j ≤ B ∧ Reach (labelledSystem (projectRules j B rs))
           (p,capState B (x j)) (dropCoordinate j x) := by
  let H := cutoff (d+1) q W b
  constructor
  · rintro ⟨t,root,valid⟩
    have someSmall : ∃ j, ¬ High j H t := by
      apply Classical.byContradiction
      intro no
      have all : ∀ j, High j H t := fun j =>
        Classical.byContradiction fun h => no ⟨j,h⟩
      obtain ⟨u,pr,good,covers,_⟩ := simultaneous_pruning pos negative valid all
      have same := pr.state
      rw [root] at same
      exact fail u.root.2 ⟨u,Prod.ext same.symm rfl,good⟩ covers
    obtain ⟨j,hj⟩ := someSmall
    exact ⟨j,(capped_root_projection j (H-1) p x).mp ⟨t,valid,cap_of_not_high hj,root⟩⟩
  · rintro ⟨j,h⟩
    obtain ⟨t,valid,_,root⟩ := (capped_root_projection (rs := rs) j (H-1) p x).mpr h
    exact ⟨t,root,valid⟩

end AckermannBVASS
