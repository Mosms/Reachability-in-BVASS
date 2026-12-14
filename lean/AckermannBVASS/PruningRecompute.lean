import AckermannBVASS.PruningDepth

namespace AckermannBVASS
namespace RecordTree

theorem recompute_node (a : PruneLabel d q) (cs : List (Annotated d q)) :
    (node a cs).recompute =
      Tree.node a.rule a.choice
        (fun j => (a.rule.update j + (a.choice j : Int) +
          (sumList ((cs.map recompute).map (fun t => t.root.2)) j : Int)).toNat)
        (cs.map recompute) := by
  rw [recompute,toRun,List.attach_map_val]
  rfl

theorem recompute_state (t : Annotated d q) : t.recompute.root.1 = t.label.rule.target :=
  t.toRun_root _

theorem original_state (t : Annotated d q) : t.original.root.1 = t.label.rule.target :=
  t.toRun_root _

def Recomputed (S : System (Fin q) d) (B : PruneBounds) (t : Annotated d q) : Prop :=
  t.recompute.Valid S ∧
    (∀ j, t.label.marked j = false → t.recompute.root.2 j = t.label.value j) ∧
    ∀ j, t.label.marked j = true →
      B.threshold (t.label.marked.level+1) ≤ t.recompute.root.2 j + B.loss * t.depth sameMask ∧
      B.threshold t.label.marked.level ≤ t.recompute.root.2 j

private theorem le_sumList_of_mem {xs : List (Vec d)} {x : Vec d} (h : x ∈ xs) (j : Fin d) :
    x j ≤ sumList xs j := by
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp h
  rw [sumList_append,sumList_cons]
  simp only [add]
  omega

theorem recompute_valid {S : System (Fin q) d} {B : PruneBounds} (hQ : B.states = q)
    (hW : maxNegative (S := S) B.loss) (t : Annotated d q)
    (good : LevelGood S B t) (distinct : DistinctOnPaths PruneLabel.key t) : Recomputed S B t := by
  cases t with
  | node a cs =>
    have budget := level_depth_bound good distinct hQ
    unfold LevelGood at good
    rw [Good] at good
    rw [DistinctOnPaths] at distinct
    have sub (c : Annotated d q) (hc : c ∈ cs) : Recomputed S B c :=
      recompute_valid hQ hW c (good.2 c hc) (distinct.2 c hc)
    let rs := cs.map recompute
    let raw : Effect d := fun j => a.rule.update j + (a.choice j : Int) +
      (sumList (rs.map (fun t => t.root.2)) j : Int)
    let k := a.marked.level
    let l := (node a cs).depth sameMask
    let labels := cs.map (PruneLabel.key ∘ label)
    have localRule : PruneLabel.Local S B a labels := by
      simpa only [labels,List.map_map] using good.1
    have loss (j : Fin d) : -(B.loss : Int) ≤ a.rule.update j := by
      obtain ⟨X,mem,_⟩ := localRule.1
      exact hW (a.rule,X) mem j
    have inheritedExact (j : Fin d) (none : PruneLabel.inherited labels j = false) :
        raw j = (a.value j : Int) := by
      have h := (localRule.2.2.2.2 j none).1
      have eq : sumList (labels.map fun c => c.2.2) j = sumList (rs.map (fun t => t.root.2)) j := by
        simp only [sumList,labels,rs,List.map_map,Function.comp_def]
        congr 1
        apply List.map_congr_left
        intro c mem
        have unmarked : c.label.marked j = false := by
          cases marked : c.label.marked j
          · rfl
          · have hm : c.label.key ∈ labels := List.mem_map.mpr ⟨c,mem,rfl⟩
            have contra := (PruneLabel.inherited_iff _ _).mpr ⟨c.label.key,hm,marked⟩
            simp [none] at contra
        have hv := (sub c mem).2.1 j unmarked
        simp [PruneLabel.key,unmarked,hv]
      rw [eq] at h
      exact h.symm
    have product_le : B.loss * l ≤ B.loss * B.budget k :=
      Nat.mul_le_mul_left B.loss budget
    have inheritedBound (j : Fin d) (yes : PruneLabel.inherited labels j = true) :
        B.threshold (k+1) ≤ (raw j).toNat + B.loss*l ∧
        B.threshold k ≤ (raw j).toNat ∧ 0 ≤ raw j := by
      obtain ⟨key,mem,hmarked⟩ := (PruneLabel.inherited_iff labels j).mp yes
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
      have marked : c.label.marked j = true := hmarked
      have cb := (sub c hc).2.2 j marked
      have step : B.threshold (k+1)+B.loss ≤ c.recompute.root.2 j + B.loss*l := by
        by_cases same : sameMask a c.label = true
        · have childDepth := depth_child hc same
          have hm := (sameMask_iff _ _).mp same
          have levelEq : c.label.marked.level = k := by simp [k,hm]
          rw [levelEq] at cb
          have hmul := Nat.mul_le_mul_left B.loss childDepth
          simp only [Nat.mul_add,Nat.mul_one] at hmul
          have hmul' : B.loss*c.depth sameMask+B.loss ≤ B.loss*l := hmul
          omega
        · have inclusion := PruneLabel.child_included good.1 (List.mem_map.mpr ⟨c,hc,rfl⟩)
          have le := inclusion.level_le
          have ne : k ≠ c.label.marked.level := by
            intro leq
            exact same ((sameMask_iff _ _).mpr (inclusion.eq_of_level_eq leq))
          have strict : k+1 ≤ c.label.marked.level := by change k ≤ c.label.marked.level at le; omega
          have bound := Nat.le_trans (B.threshold_mono strict) cb.2
          have fuel := Nat.mul_le_mul_left B.loss (depth_pos sameMask (node a cs))
          simp only [Nat.mul_one] at fuel
          have fuel' : B.loss ≤ B.loss*l := fuel
          omega
      have sumC : c.recompute.root.2 j ≤ sumList (rs.map (fun t => t.root.2)) j :=
        le_sumList_of_mem ((List.mem_map (f := fun t : Tree d (Fin q) => t.root.2)).mpr
          ⟨c.recompute,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩) j
      have threshold := B.threshold_succ k
      have lossJ := loss j
      have rawBound : (c.recompute.root.2 j : Int) ≤ raw j + (B.loss : Int) := by
        change _ ≤ a.rule.update j + (a.choice j : Int) +
          (sumList (rs.map (fun t => t.root.2)) j : Int) + (B.loss : Int)
        omega
      have nonneg : 0 ≤ raw j := by omega
      have cast := Int.toNat_of_nonneg nonneg
      exact ⟨by omega,by omega,nonneg⟩
    have rawGood (j : Fin d) : 0 ≤ raw j := by
      cases parent : PruneLabel.inherited labels j
      · rw [inheritedExact j parent]
        exact Int.natCast_nonneg _
      · exact (inheritedBound j parent).2.2
    have rawOutput (j : Fin d) : (node a cs).recompute.root.2 j = (raw j).toNat := by
      rw [recompute_node]
      rfl
    refine ⟨?_,?_,?_⟩
    · rw [recompute_node]
      apply Tree.valid_node localRule.1
      · have states : rs.map (fun t => t.root.1) = labels.map Prod.fst := by
          simp only [rs,labels,List.map_map,Function.comp_def]
          congr 1
          funext c
          exact recompute_state c
        exact states.trans localRule.2.1
      · intro j
        exact Int.toNat_of_nonneg (rawGood j)
      · intro u mem
        obtain ⟨c,hc,rfl⟩ := List.mem_map.mp mem
        exact (sub c hc).1
    · intro j unmarked
      have noChild : PruneLabel.inherited labels j = false := by
        cases h : PruneLabel.inherited labels j
        · rfl
        · have yes := localRule.2.2.2.1 j h
          change a.marked j = false at unmarked
          simp [unmarked] at yes
      rw [rawOutput,inheritedExact j noChild,Int.toNat_natCast]
      rfl
    · intro j marked
      rw [rawOutput]
      change B.threshold (k+1) ≤ (raw j).toNat+B.loss*l ∧ B.threshold k ≤ (raw j).toNat
      cases parent : PruneLabel.inherited labels j
      · rw [inheritedExact j parent,Int.toNat_natCast]
        have bound := (localRule.2.2.2.2 j parent).2 marked
        change B.threshold (k+1) ≤ a.value j at bound
        have le := B.threshold_mono (show k ≤ k+1 by omega)
        omega
      · have h := inheritedBound j parent
        exact ⟨h.1,h.2.1⟩
termination_by sizeOf t
decreasing_by
  subst t
  have h := List.sizeOf_lt_of_mem hc
  simp only [RecordTree.node.sizeOf_spec]
  omega

theorem foldl_maximum (l : List Nat) (n : Nat) : l.foldl max n = max n (maximum l) := by
  induction l generalizing n with
  | nil => simp [maximum]
  | cons a l ih => simp [ih,maximum,Nat.max_assoc]

theorem toRun_height (t : Annotated d q)
    (output : PruneLabel d q → List (Tree d (Fin q)) → Vec d) :
    (toRun output t).height = t.depth (fun _ _ => true) := by
  cases t with
  | node a cs =>
    rw [toRun,Tree.height,depth,List.attach_map_val,foldl_maximum]
    simp only [Nat.max_eq_right (Nat.zero_le _),ite_true]
    rw [List.map_map]
    congr 2
    apply List.map_congr_left
    intro c _
    exact toRun_height c.val output
termination_by sizeOf t
decreasing_by
  subst t
  have h := List.sizeOf_lt_of_mem c.property
  simp only [RecordTree.node.sizeOf_spec]
  omega

end RecordTree
end AckermannBVASS
