import AckermannBVASS.PruningRecords

namespace AckermannBVASS
namespace RecordTree

private theorem sum_map_add (l : List α) (f g : α → Nat) :
    (l.map (fun a => f a + g a)).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

private theorem sum_zeros (l : List α) : (l.map fun _ => (0 : Nat)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem sum_indicator {keys : List Nat} (distinct : keys.Nodup) {k : Nat}
    (mem : k ∈ keys) : (keys.map fun a => if k = a then 1 else 0).sum = 1 := by
  induction keys with
  | nil => simp at mem
  | cons a keys ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · have notMem := (List.nodup_cons.mp distinct).1
      have zero : (keys.map fun x => if k = x then 1 else 0) = keys.map fun _ => 0 := by
        apply List.map_congr_left
        intro x hx
        by_cases e : k = x
        · exact (notMem (e.symm ▸ hx)).elim
        · simp [e]
      simp [zero,sum_zeros]
    · have h := ih (List.nodup_cons.mp distinct).2 tail
      have ne : k ≠ a := by
        intro e
        exact (List.nodup_cons.mp distinct).1 (e ▸ tail)
      simp [ne,h]

private theorem sum_counts (key : α → Nat) (l : List α) (keys : List Nat)
    (distinct : keys.Nodup) (full : ∀ x ∈ l, key x ∈ keys) :
    (keys.map fun k => (l.filter (fun a => decide (key a = k))).length).sum = l.length := by
  induction l with
  | nil => simp [sum_zeros]
  | cons a l ih =>
    have eq : (keys.map fun k => ((a :: l).filter (fun b => decide (key b = k))).length) =
        keys.map (fun k => (if key a = k then 1 else 0) + (l.filter (fun b => decide (key b = k))).length) := by
      apply List.map_congr_left
      intro k _
      by_cases h : key a = k <;> simp [h,Nat.add_comm]
    rw [eq,sum_map_add,sum_indicator distinct (full a (by simp)),ih (fun x hx => full x (by simp [hx]))]
    simp [Nat.add_comm]

private theorem sum_map_le (l : List α) (f g : α → Nat) (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact Nat.add_le_add (h a (by simp)) (ih (fun b hb => h b (by simp [hb])))

abbrev Annotated (d q : Nat) := RecordTree (PruneLabel d q)

def sameMask (a b : PruneLabel d q) : Bool := decide (∀ j, a.marked j = b.marked j)

theorem sameMask_iff (a b : PruneLabel d q) : sameMask a b = true ↔ a.marked = b.marked := by
  simp only [sameMask,decide_eq_true_eq]
  exact ⟨funext,congrFun⟩

def LevelGood (S : System (Fin q) d) (B : PruneBounds) (t : Annotated d q) : Prop :=
  Good (fun a cs => PruneLabel.Local S B a (cs.map PruneLabel.key)) t

theorem levelGood_subset {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    {l : List (PruneLabel d q)} (branch : Branch t l) (good : LevelGood S B t) :
    l.Pairwise (fun a b => a.marked.Includes b.marked) :=
  (branch.chained good (fun _ _ h _ hc => PruneLabel.child_included h hc)).pairwise
    (fun _ _ _ h₁ h₂ => h₁.trans h₂)

private theorem branch_subset_keys {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    {l : List (PruneLabel d q)} (branch : Branch t l) (good : LevelGood S B t)
    {a : PruneLabel d q} (mem : a ∈ l) : a.key ∈ PruneLabel.keysAt B a.marked q := by
  obtain ⟨_,h⟩ := branch.all_good good mem
  exact h.2.2.1.mem_keysAt

theorem branch_one_level {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    {l : List (PruneLabel d q)} (branch : Branch t l) (good : LevelGood S B t)
    (distinct : DistinctOnPaths PruneLabel.key t) (hQ : B.states = q) (k : Nat) :
    (l.filter (fun a => decide (a.marked.level = k))).length ≤ B.budget k := by
  let ls := l.filter (fun a => decide (a.marked.level = k))
  have nodup : (ls.map PruneLabel.key).Nodup :=
    (List.filter_sublist.map _).nodup (branch.nodup_keys distinct)
  change ls.length ≤ B.budget k
  cases eq : ls with
  | nil => exact Nat.zero_le _
  | cons a tail =>
    have ha : a ∈ ls := by simp [eq]
    have inFilter (b : PruneLabel d q) (hb : b ∈ ls) : b ∈ l ∧ b.marked.level = k := by
      simpa [ls] using List.mem_filter.mp hb
    have ⟨memA,levelA⟩ := inFilter a ha
    have count : (ls.map PruneLabel.key).length ≤ (PruneLabel.keysAt B a.marked q).length := by
      apply nodup.length_le_of_subset
      intro key mem
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
      have ⟨memB,levelB⟩ := inFilter b hb
      have masks : b.marked = a.marked := by
        have cmp := pairwise_comparable (levelGood_subset branch good) memB memA
        rcases cmp with e | e | e
        · rw [e]
        · exact e.eq_of_level_eq (levelB.trans levelA.symm)
        · exact (e.eq_of_level_eq (levelA.trans levelB.symm)).symm
      have inKeys := branch_subset_keys branch good memB
      simpa [masks] using inKeys
    rw [List.length_map,PruneLabel.keysAt_length,levelA,eq] at count
    simpa [PruneBounds.budget,hQ] using count

theorem branch_length_bound {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    {l : List (PruneLabel d q)} (branch : Branch t l) (good : LevelGood S B t)
    (distinct : DistinctOnPaths PruneLabel.key t) (hQ : B.states = q) (hW : 1 ≤ B.loss) :
    l.length ≤ B.threshold (d+1) := by
  rw [← sum_counts (fun a => a.marked.level) l (List.range (d+1)) List.nodup_range
    (fun a _ => List.mem_range.mpr (Nat.lt_succ_of_le a.marked.level_le_dimension))]
  exact Nat.le_trans (sum_map_le _ _ _ (fun k _ => branch_one_level branch good distinct hQ k))
    (B.cumulative_budget_bound hW (d+1))

theorem level_depth_bound {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    (good : LevelGood S B t) (distinct : DistinctOnPaths PruneLabel.key t) (hQ : B.states = q) :
    t.depth sameMask ≤ B.budget t.label.marked.level := by
  obtain ⟨l,branch,chain,len⟩ := depth_attained sameMask t
  obtain ⟨tail,eq⟩ := branch.head_eq
  have mapped : l.Pairwise (fun a b : PruneLabel d q => a.marked = b.marked) :=
    (show Chain (fun a b => a.marked = b.marked) l from chain_cast chain).pairwise
      (fun _ _ _ h₁ h₂ => h₁.trans h₂)
  have all (a : PruneLabel d q) (ha : a ∈ l) : a.marked.level = t.label.marked.level := by
    rw [eq] at ha mapped
    rcases List.mem_cons.mp ha with e | other
    · rw [e]
    · rw [(List.pairwise_cons.mp mapped).1 _ other]
  have filtered : l.filter (fun a => decide (a.marked.level = t.label.marked.level)) = l :=
    List.filter_eq_self.mpr (fun a ha => by simp [all a ha])
  have b := branch_one_level branch good distinct hQ t.label.marked.level
  rwa [filtered,len] at b
where
  chain_cast {l : List (PruneLabel d q)} (h : Chain (fun a b => sameMask a b = true) l) :
      Chain (fun a b => a.marked = b.marked) l := by
    induction h with
    | nil => exact .nil
    | singleton => exact .singleton _
    | cons h _ ih => exact .cons ((sameMask_iff _ _).mp h) ih

theorem full_depth_bound {S : System (Fin q) d} {B : PruneBounds} {t : Annotated d q}
    (good : LevelGood S B t) (distinct : DistinctOnPaths PruneLabel.key t) (hQ : B.states = q)
    (hW : 1 ≤ B.loss) : t.depth (fun _ _ => true) ≤ B.threshold (d+1) := by
  obtain ⟨l,branch,_,len⟩ := depth_attained (fun _ _ => true) t
  rw [← len]
  exact branch_length_bound branch good distinct hQ hW

end RecordTree
end AckermannBVASS
