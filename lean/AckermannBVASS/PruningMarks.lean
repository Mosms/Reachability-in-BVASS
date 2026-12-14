import AckermannBVASS.PruningThresholds

namespace AckermannBVASS

abbrev MarkMask (d : Nat) := Fin d → Bool

namespace MarkMask

def remaining (K : MarkMask d) : List (Fin d) := (List.finRange d).filter fun j => !K j

def level (K : MarkMask d) : Nat := K.remaining.length

def Includes (J K : MarkMask d) : Prop := ∀ j, K j = true → J j = true

theorem Includes.trans {J K M : MarkMask d} (jk : J.Includes K) (km : K.Includes M) :
    J.Includes M := fun j h => jk j (km j h)

@[simp] theorem mem_remaining {K : MarkMask d} (j : Fin d) : j ∈ K.remaining ↔ K j = false := by
  simp [remaining]

theorem remaining_sublist (K : MarkMask d) : K.remaining.Sublist (List.finRange d) :=
  List.filter_sublist

theorem remaining_nodup (K : MarkMask d) : K.remaining.Nodup :=
  K.remaining_sublist.nodup (List.nodup_finRange d)

theorem level_le_dimension (K : MarkMask d) : K.level ≤ d := by
  simpa [level] using K.remaining_sublist.length_le

theorem Includes.sublist {J K : MarkMask d} (h : J.Includes K) :
    J.remaining.Sublist K.remaining := by
  unfold remaining
  apply filter_sublist_of_imp (fun j => ?_)
  cases hk : K j <;> cases hj : J j <;> simp_all [Includes]
where
  filter_sublist_of_imp {α : Type} {p q : α → Bool}
      (h : ∀ j, p j = true → q j = true) (l : List α) :
      (l.filter p).Sublist (l.filter q) := by
    induction l with
    | nil => exact .slnil
    | cons j js ih =>
      cases hp : p j <;> cases hq : q j
      · simpa [hp,hq] using ih
      · simpa [hp,hq] using ih.cons j
      · exact (Bool.noConfusion ((h j hp).symm.trans hq))
      · simpa [hp,hq] using ih.cons_cons j

theorem Includes.level_le {J K : MarkMask d} (h : J.Includes K) : J.level ≤ K.level :=
  h.sublist.length_le

theorem Includes.eq_of_level_eq {J K : MarkMask d} (h : J.Includes K) (levels : J.level = K.level) :
    J = K := by
  have eq := h.sublist.eq_of_length levels
  funext j
  have mem : J j = false ↔ K j = false := by
    rw [← mem_remaining, ← mem_remaining, eq]
  cases hj : J j <;> cases hk : K j <;> simp_all

def sorted (K : MarkMask d) (x : Vec d) : List (Fin d) :=
  K.remaining.mergeSort fun a b => decide (x b ≤ x a)

theorem sorted_length (K : MarkMask d) (x : Vec d) : (K.sorted x).length = K.level := by
  simp [sorted,level]

theorem sorted_nodup (K : MarkMask d) (x : Vec d) : (K.sorted x).Nodup :=
  (List.mergeSort_perm ..).symm.nodup K.remaining_nodup

@[simp] theorem mem_sorted (K : MarkMask d) (x : Vec d) (j : Fin d) :
    j ∈ K.sorted x ↔ K j = false := by
  simp [sorted]

theorem sorted_pairwise (K : MarkMask d) (x : Vec d) :
    (K.sorted x).Pairwise (fun a b => x b ≤ x a) := by
  unfold sorted
  apply List.Pairwise.imp (R := fun a b => decide (x b ≤ x a) = true)
  · simp
  · apply List.pairwise_mergeSort
    · intro a b c ab bc
      simp only [decide_eq_true_eq] at ab bc ⊢
      omega
    · intro a b
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega

/-- Length of the largest qualifying nonempty prefix, with zero as a default. -/
def markCount (B : PruneBounds) (x : Vec d) (cs : List (Fin d)) : Nat :=
  RecordTree.maximum ((List.range cs.length).filterMap fun i =>
    match cs[i]? with
    | some j => if B.threshold (cs.length-i) ≤ x j then some (i+1) else none
    | none => none)

private theorem mem_candidates (B : PruneBounds) (x : Vec d) (cs : List (Fin d)) (i : Nat) :
    i ∈ ((List.range cs.length).filterMap fun k =>
    match cs[k]? with
    | some j => if B.threshold (cs.length-k) ≤ x j then some (k+1) else none
    | none => none) ↔
    ∃ (k : Nat) (hk : k < cs.length), i = k+1 ∧ B.threshold (cs.length-k) ≤ x cs[k] := by
  constructor
  · intro h
    obtain ⟨k,mem,eq⟩ := List.mem_filterMap.mp h
    have hk := List.mem_range.mp mem
    rw [List.getElem?_eq_getElem hk] at eq
    by_cases ok : B.threshold (cs.length-k) ≤ x cs[k]
    · simp [ok] at eq
      exact ⟨k,hk,eq.symm,ok⟩
    · simp [ok] at eq
  · rintro ⟨k,hk,rfl,ok⟩
    exact List.mem_filterMap.mpr ⟨k,List.mem_range.mpr hk,by
      simp [List.getElem?_eq_getElem hk,ok]⟩

theorem markCount_le (B : PruneBounds) (x : Vec d) (cs : List (Fin d)) :
    markCount B x cs ≤ cs.length := by
  apply RecordTree.maximum_le
  intro i mem
  obtain ⟨k,hk,rfl,_⟩ := (mem_candidates B x cs i).mp mem
  omega

theorem markCount_maximal (B : PruneBounds) (x : Vec d) (cs : List (Fin d))
    (i : Nat) (hi : i < cs.length) (after : markCount B x cs ≤ i) :
    x cs[i] < B.threshold (cs.length-i) := by
  by_cases bad : B.threshold (cs.length-i) ≤ x cs[i]
  · have h := RecordTree.le_maximum ((mem_candidates B x cs (i+1)).mpr ⟨i,hi,rfl,bad⟩)
    change i+1 ≤ markCount B x cs at h
    omega
  · omega

theorem markCount_attains (B : PruneBounds) (x : Vec d) (cs : List (Fin d))
    (positive : 0 < markCount B x cs) :
    ∃ (k : Nat) (hk : k < cs.length), markCount B x cs = k+1 ∧ B.threshold (cs.length-k) ≤ x cs[k] :=
  (mem_candidates B x cs _).mp (RecordTree.maximum_pos_attained positive)

def mark (B : PruneBounds) (x : Vec d) (K : MarkMask d) : MarkMask d :=
  let cs := K.sorted x
  let a := markCount B x cs
  fun j => K j || decide (j ∈ cs.take a)

theorem mark_includes (B : PruneBounds) (x : Vec d) (K : MarkMask d) : (mark B x K).Includes K := by
  intro j hj
  simp [mark,hj]

theorem mark_remaining (B : PruneBounds) (x : Vec d) (K : MarkMask d) (j : Fin d) :
    j ∈ (mark B x K).remaining ↔ j ∈ (K.sorted x).drop (markCount B x (K.sorted x)) := by
  let cs := K.sorted x
  let a := markCount B x cs
  have nd : (cs.take a ++ cs.drop a).Nodup := by
    rw [List.take_append_drop]
    exact K.sorted_nodup x
  have all := (List.nodup_append.mp nd).2.2
  have both : j ∈ cs ↔ j ∈ cs.take a ∨ j ∈ cs.drop a := by
    rw [← List.mem_append, List.take_append_drop]
  have disjoint (h1 : j ∈ cs.take a) (h2 : j ∈ cs.drop a) : False := all j h1 j h2 rfl
  rw [mem_remaining]
  change (K j || decide (j ∈ cs.take a)) = false ↔ j ∈ cs.drop a
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
  rw [← mem_sorted K x j]
  exact ⟨fun ⟨mem,no⟩ => (both.mp mem).resolve_left no,
    fun hd => ⟨both.mpr (.inr hd),fun ht => disjoint ht hd⟩⟩

theorem mark_level (B : PruneBounds) (x : Vec d) (K : MarkMask d) :
    (mark B x K).level = (K.sorted x).length - markCount B x (K.sorted x) := by
  let cs := K.sorted x
  let a := markCount B x cs
  have left := (mark B x K).remaining_nodup.length_le_of_subset
    (fun j hj => (mark_remaining B x K j).mp hj)
  have right := ((K.sorted_nodup x).sublist (List.drop_sublist a cs)).length_le_of_subset
    (fun j hj => (mark_remaining B x K j).mpr hj)
  change (mark B x K).remaining.length ≤ (cs.drop a).length at left
  change (cs.drop a).length ≤ (mark B x K).remaining.length at right
  unfold level
  rw [Nat.le_antisymm left right,List.length_drop]

theorem newly_marked_bound (B : PruneBounds) (x : Vec d) (K : MarkMask d) (j : Fin d)
    (now : mark B x K j = true) (was : K j = false) :
    B.threshold ((mark B x K).level+1) ≤ x j := by
  let cs := K.sorted x
  let a := markCount B x cs
  have mem : j ∈ cs.take a := by simpa [mark,was,cs,a] using now
  have indexed := List.mem_take_iff_getElem.mp mem
  obtain ⟨k,hk,ak,bound⟩ :=
    markCount_attains B x cs (by
      obtain ⟨i,hi,_⟩ := indexed
      change 0 < a
      omega)
  change a = k+1 at ak
  rw [mark_level]
  change B.threshold (cs.length-a+1) ≤ x j
  have index : cs.length-a+1 = cs.length-k := by omega
  rw [index]
  have le : x cs[k] ≤ x j := by
    obtain ⟨i,hi,eq⟩ := indexed
    have inRange : i < cs.length := by omega
    by_cases e : i = k
    · subst i
      rw [eq]
      exact Nat.le_refl _
    · have less : i < k := by omega
      have h := (K.sorted_pairwise x).rel_getElem_of_lt inRange hk less
      simpa [eq] using h
  exact Nat.le_trans bound le

theorem unmarked_bounds (B : PruneBounds) (x : Vec d) (K : MarkMask d) :
    ∃ cs : List (Fin d), cs.length = (mark B x K).level ∧
      (∀ j, j ∈ cs ↔ mark B x K j = false) ∧
      ∀ i (hi : i < cs.length), x cs[i] < B.threshold (cs.length-i) := by
  let cs := K.sorted x
  let a := markCount B x cs
  refine ⟨cs.drop a,?_,?_,?_⟩
  · rw [List.length_drop,mark_level]
  · intro j
    rw [← mem_remaining,mark_remaining]
  · intro i hi
    rw [List.length_drop] at hi
    rw [List.getElem_drop,List.length_drop]
    have h := markCount_maximal B x cs (a+i) (by omega) (by change a ≤ a+i; omega)
    have eq : cs.length-(a+i) = cs.length-a-i := by omega
    simpa [eq] using h

end MarkMask
end AckermannBVASS
