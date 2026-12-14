import AckermannBVASS.RecordPruning

namespace AckermannBVASS.RecordTree

inductive Branch : RecordTree α → List α → Prop where
  | root : Branch (.node a cs) [a]
  | extend : c ∈ cs → Branch c l → Branch (.node a cs) (a :: l)

theorem Branch.nonempty {t : RecordTree α} {l : List α} (b : Branch t l) : l ≠ [] := by
  cases b <;> simp

theorem Branch.root_mem {t : RecordTree α} {l : List α} (b : Branch t l) : t.label ∈ l := by
  cases b <;> simp [label]

theorem Branch.head_eq {t : RecordTree α} {l : List α} (b : Branch t l) :
    ∃ rest, l = t.label :: rest := by
  cases b <;> exact ⟨_,rfl⟩

theorem Branch.subtree_of_mem {t : RecordTree α} {l : List α} (b : Branch t l) {a : α}
    (mem : a ∈ l) : ∃ u : RecordTree α, u.Subtree t ∧ u.label = a := by
  induction b with
  | root =>
    simp at mem
    subst a
    exact ⟨_,.self _,rfl⟩
  | extend child _ ih =>
    rcases List.mem_cons.mp mem with eq | onChild
    · subst a
      exact ⟨_,.self _,rfl⟩
    · obtain ⟨u,below,eq⟩ := ih onChild
      exact ⟨u,.child child below,eq⟩

theorem Branch.nodup_keys {t : RecordTree α} {l : List α} {key : α → β}
    (b : Branch t l) (distinct : DistinctOnPaths key t) : (l.map key).Nodup := by
  induction b with
  | root => simp
  | @extend cs c l a mem tail ih =>
    rw [DistinctOnPaths] at distinct
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih (distinct.2 c mem)⟩
    intro conflict
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp conflict
    obtain ⟨t,below,target⟩ := tail.subtree_of_mem hx
    exact distinct.1 c mem t below (by rw [target,eq])

inductive Chain (r : α → α → Prop) : List α → Prop where
  | nil : Chain r []
  | singleton (a : α) : Chain r [a]
  | cons : r a b → Chain r (b :: l) → Chain r (a :: b :: l)

theorem Branch.chained {t : RecordTree α} {l : List α} {r : α → α → Prop}
    {localRule : α → List α → Prop} (b : Branch t l)
    (good : Good localRule t)
    (next : ∀ a cs, localRule a cs → ∀ c ∈ cs, r a c) : Chain r l := by
  induction b with
  | root => exact .singleton _
  | @extend cs c l a mem tail ih =>
    rw [Good] at good
    have step := next a (cs.map label) good.1 c.label (List.mem_map.mpr ⟨c,mem,rfl⟩)
    obtain ⟨rest,rfl⟩ := tail.head_eq
    exact .cons step (ih (good.2 c mem))

def maximum (xs : List Nat) : Nat := xs.foldr max 0

theorem maximum_le {xs : List Nat} {n : Nat} (h : ∀ x ∈ xs, x ≤ n) :
    maximum xs ≤ n := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    change max x (maximum xs) ≤ n
    exact Nat.max_le.mpr ⟨h x (by simp),ih (fun y hy => h y (by simp [hy]))⟩

theorem le_maximum {xs : List Nat} {n : Nat} (h : n ∈ xs) : n ≤ maximum xs := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    change n ≤ max x (maximum xs)
    rcases List.mem_cons.mp h with rfl | hr
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih hr) (Nat.le_max_right ..)

theorem maximum_pos_attained {xs : List Nat} (h : 0 < maximum xs) : maximum xs ∈ xs := by
  induction xs with
  | nil => simp [maximum] at h
  | cons x xs ih =>
    change 0 < max x (maximum xs) at h
    change max x (maximum xs) ∈ x :: xs
    by_cases le : maximum xs ≤ x
    · rw [Nat.max_eq_left le]
      exact List.mem_cons_self
    · rw [Nat.max_eq_right (Nat.le_of_not_ge le)] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)

def depth (allow : α → α → Bool) (t : RecordTree α) : Nat :=
  match t with
  | .node a cs => 1 + maximum
    (cs.attach.map fun c => if allow a c.val.label then depth allow c.val else 0)
termination_by sizeOf t
decreasing_by exact child_size_lt c.property

theorem depth_pos (allow : α → α → Bool) (t : RecordTree α) : 0 < t.depth allow := by
  cases t
  rw [depth]
  omega

theorem depth_child {allow : α → α → Bool} {a : α} {cs : List (RecordTree α)}
    {c : RecordTree α} (mem : c ∈ cs) (edge : allow a c.label = true) :
    c.depth allow + 1 ≤ (node a cs).depth allow := by
  rw [depth]
  let f := fun v : {x // x ∈ cs} => if allow a v.val.label then v.val.depth allow else 0
  have hf : f ⟨c,mem⟩ ∈ cs.attach.map f :=
    List.mem_map.mpr ⟨⟨c,mem⟩,by simp,rfl⟩
  have h := le_maximum hf
  simp only [f,edge, ↓reduceIte] at h
  omega

theorem depth_attained (allow : α → α → Bool) (t : RecordTree α) :
    ∃ l, Branch t l ∧ Chain (fun a b => allow a b = true) l ∧ l.length = t.depth allow := by
  cases t with
  | node a cs =>
    let f := fun v : {x // x ∈ cs} => if allow a v.val.label then v.val.depth allow else 0
    rw [depth]
    change ∃ l, Branch (node a cs) l ∧ _ ∧ l.length = 1 + maximum (cs.attach.map f)
    by_cases empty : maximum (cs.attach.map f) = 0
    · exact ⟨[a],.root,.singleton _,by simp [empty]⟩
    · obtain ⟨c,_,val⟩ := List.mem_map.mp (maximum_pos_attained (Nat.pos_of_ne_zero empty))
      have ok : allow a c.val.label = true := by
        by_cases h : allow a c.val.label = true
        · exact h
        · have hf : f c = 0 := by simp [f,h]
          exact (empty (val.symm.trans hf)).elim
      have eq : c.val.depth allow = maximum (cs.attach.map f) := by
        simpa [f,ok] using val
      obtain ⟨l,branch,chain,len⟩ := depth_attained allow c.val
      have chainHere : Chain (fun x y => allow x y = true) (a :: l) := by
        obtain ⟨rest,rfl⟩ := branch.head_eq
        exact .cons ok chain
      exact ⟨a :: l,.extend c.property branch,chainHere,by simp [len,eq,Nat.add_comm]⟩
termination_by sizeOf t
decreasing_by
  subst t
  exact child_size_lt c.property

end AckermannBVASS.RecordTree
