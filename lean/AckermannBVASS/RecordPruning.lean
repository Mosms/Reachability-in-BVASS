import AckermannBVASS.TreeContexts

namespace AckermannBVASS

inductive RecordTree (α : Type) where
  | node (label : α) (children : List (RecordTree α))

namespace RecordTree

def label : RecordTree α → α
  | .node a _ => a

inductive Subtree : RecordTree α → RecordTree α → Prop where
  | self (t) : Subtree t t
  | child : v ∈ cs → Subtree u v → Subtree u (.node a cs)

theorem Subtree.trans {u v w : RecordTree α} (first : u.Subtree v) (second : v.Subtree w) :
    u.Subtree w := by
  induction second with
  | self => exact first
  | child mem _ ih => exact .child mem (ih first)

theorem Subtree.size_le {u v : RecordTree α} (h : u.Subtree v) :
    sizeOf u ≤ sizeOf v := by
  induction h with
  | self => exact Nat.le_refl _
  | child mem _ ih =>
    have edge := List.sizeOf_lt_of_mem mem
    simp only [RecordTree.node.sizeOf_spec]
    omega

theorem child_size_lt {t : RecordTree α} {a : α} {cs : List (RecordTree α)} (h : t ∈ cs) :
    sizeOf t < sizeOf (node a cs) := by
  have hs := List.sizeOf_lt_of_mem h
  simp only [RecordTree.node.sizeOf_spec]
  omega

def Good (localRule : α → List α → Prop) (t : RecordTree α) : Prop :=
  match t with
  | .node a cs => localRule a (cs.map label) ∧ ∀ c ∈ cs, Good localRule c
termination_by sizeOf t
decreasing_by exact child_size_lt ‹_ ∈ _›

theorem Good.subtree {localRule : α → List α → Prop} {u v : RecordTree α}
    (h : Good localRule v) (down : Subtree u v) : Good localRule u := by
  induction down with
  | self => exact h
  | child mem _ ih =>
    rw [Good] at h
    exact ih (h.2 _ mem)

def DistinctOnPaths (key : α → β) (t : RecordTree α) : Prop :=
  match t with
  | .node a cs =>
      (∀ c ∈ cs, ∀ v : RecordTree α, v.Subtree c → key v.label ≠ key a) ∧
      ∀ c ∈ cs, DistinctOnPaths key c
termination_by sizeOf t
decreasing_by exact child_size_lt ‹_ ∈ _›

inductive Pruning (key : α → β) : RecordTree α → RecordTree α → Prop where
  | retain : Pointwise (Pruning key) cs ds → Pruning key (.node a cs) (.node a ds)
  | skip : v ∈ cs → u.Subtree v → key u.label = key a → Pruning key u w →
      Pruning key (.node a cs) w

theorem Pruning.key_eq {key : α → β} {t u : RecordTree α} (h : Pruning key t u) :
    key t.label = key u.label := by
  refine Pruning.rec (motive_1 := fun t u _ => key t.label = key u.label)
    (motive_2 := fun _ _ _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial) h
  · intros
    rfl
  · intro cs c u a w mem down eq _ ih
    exact eq.symm.trans ih

theorem Pruning.subtrees_from {key : α → β} {t u : RecordTree α} (h : Pruning key t u) :
    ∀ v : RecordTree α, v.Subtree u → ∃ w : RecordTree α, w.Subtree t ∧ w.label = v.label := by
  let m₁ (t u : RecordTree α) := ∀ v : RecordTree α, v.Subtree u →
    ∃ w : RecordTree α, w.Subtree t ∧ w.label = v.label
  let m₂ (cs ds : List (RecordTree α)) := ∀ c ∈ ds, ∀ v : RecordTree α, v.Subtree c →
    ∃ a ∈ cs, ∃ w : RecordTree α, w.Subtree a ∧ w.label = v.label
  refine Pruning.rec (motive_1 := fun t u _ => m₁ t u)
    (motive_2 := fun cs ds _ => m₂ cs ds) ?_ ?_ ?_ ?_ h
  · intro cs ds a _ ih v below
    cases below with
    | self => exact ⟨.node a cs,.self _,rfl⟩
    | child mem down =>
      obtain ⟨child,childMem,w,under,eq⟩ := ih _ mem _ down
      exact ⟨w,.child childMem under,eq⟩
  · intro cs c u a w mem down _ _ ih v under
    obtain ⟨r,below,eq⟩ := ih v under
    exact ⟨r,.child mem (below.trans down),eq⟩
  · simp [m₂]
  · intro x y xs ys _ _ one tail c mem v down
    cases List.mem_cons.mp mem with
    | inl eq =>
      subst c
      obtain ⟨w,below,he⟩ := one v down
      exact ⟨x,by simp,w,below,he⟩
    | inr rest =>
      obtain ⟨a,memA,w,below,he⟩ := tail c rest v down
      exact ⟨a,by simp [memA],w,below,he⟩

private theorem pruneChildren {key : α → β} {localRule : α → List α → Prop}
    (cs : List (RecordTree α))
    (prune : ∀ c ∈ cs, ∃ u, Pruning key c u ∧ Good localRule u ∧ DistinctOnPaths key u) :
    ∃ ds, Pointwise (Pruning key) cs ds ∧
      cs.map (key ∘ label) = ds.map (key ∘ label) ∧
      (∀ u ∈ ds, Good localRule u ∧ DistinctOnPaths key u ∧ ∃ c ∈ cs, Pruning key c u) := by
  induction cs with
  | nil => exact ⟨[],.nil,rfl,by simp⟩
  | cons c cs ih =>
    obtain ⟨u,pu,good,distinct⟩ := prune c (by simp)
    obtain ⟨ds,pr,keys,each⟩ := ih (fun v hv => prune v (by simp [hv]))
    refine ⟨u :: ds,.cons pu pr,by simp [pu.key_eq,keys],?_⟩
    intro v hv
    cases List.mem_cons.mp hv with
    | inl eq =>
      subst v
      exact ⟨good,distinct,c,by simp,pu⟩
    | inr mem =>
      obtain ⟨gd,di,a,ha,pr⟩ := each v mem
      exact ⟨gd,di,a,by simp [ha],pr⟩

theorem prune_distinct {key : α → β} {localRule : α → List α → Prop}
    (same : ∀ a cs ds, cs.map key = ds.map key → localRule a cs → localRule a ds)
    (t : RecordTree α) (good : Good localRule t) :
    ∃ u, Pruning key t u ∧ Good localRule u ∧ DistinctOnPaths key u := by
  cases t with
  | node a cs =>
    by_cases collision : ∃ c ∈ cs, ∃ v : RecordTree α, v.Subtree c ∧ key v.label = key a
    · obtain ⟨c,mem,v,under,eq⟩ := collision
      obtain ⟨u,pr,gu,di⟩ := prune_distinct same v (good.subtree (.child mem under))
      exact ⟨u,.skip mem under eq pr,gu,di⟩
    · rw [Good] at good
      obtain ⟨ds,pr,keys,each⟩ := pruneChildren cs
        (fun c mem => prune_distinct same c (good.2 c mem))
      refine ⟨.node a ds,.retain pr,?_,?_⟩
      · rw [Good]
        refine ⟨same _ _ _ ?_ good.1,fun u hu => (each u hu).1⟩
        simpa only [List.map_map] using keys
      · rw [DistinctOnPaths]
        refine ⟨?_,fun u hu => (each u hu).2.1⟩
        intro u hu v below eq
        obtain ⟨c,mem,pc⟩ := (each u hu).2.2
        obtain ⟨w,down,he⟩ := pc.subtrees_from v below
        exact collision ⟨c,mem,w,down,by rw [he,eq]⟩
termination_by sizeOf t
decreasing_by
  · have small := under.size_le
    have step := child_size_lt (a := a) mem
    subst t
    exact Nat.lt_of_le_of_lt small step
  · subst t
    exact child_size_lt mem

end RecordTree
end AckermannBVASS
