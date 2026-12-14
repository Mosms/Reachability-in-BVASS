import AckermannBVASS.Walks

namespace AckermannBVASS

/-- Merge two sequences preserving the order from each source. -/
inductive InOrderMerge : List α → List α → List α → Prop where
  | nil : InOrderMerge [] [] []
  | left : InOrderMerge a b c → InOrderMerge (x::a) b (x::c)
  | right : InOrderMerge a b c → InOrderMerge a (x::b) (x::c)

theorem InOrderMerge.append {a b c x y z : List α}
    (first : InOrderMerge a b c) (rest : InOrderMerge x y z) :
    InOrderMerge (a++x) (b++y) (c++z) := by
  induction first with
  | nil => exact rest
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem InOrderMerge.ordered (a b : List α) : InOrderMerge a b (a++b) := by
  induction a with
  | nil =>
    induction b with
    | nil => exact .nil
    | cons _ _ ih => exact .right ih
  | cons _ _ ih => exact .left ih

theorem InOrderMerge.reverse_order (a b : List α) : InOrderMerge a b (b++a) := by
  induction b with
  | nil =>
    have h := InOrderMerge.ordered a ([] : List α)
    simpa using h
  | cons _ _ ih => exact .right ih

theorem InOrderMerge.effect {a b c : List (Effect d)} (merge : InOrderMerge a b c) :
    wordEffect c = addEffect (wordEffect a) (wordEffect b) := by
  funext j
  induction merge with
  | nil => rfl
  | left _ ih =>
    simp only [wordEffect_cons,addEffect] at ih ⊢
    omega
  | right _ ih =>
    simp only [wordEffect_cons,addEffect] at ih ⊢
    omega

/-- Each word keeps its own initial counters. Hence any order-preserving
    merge executes from the sum of the initial vectors. -/
theorem InOrderMerge.trace {a b c : List (Effect d)} {x₁ y₁ x₂ y₂ : Effect d}
    (order : InOrderMerge a b c) (leftRun : Trace x₁ a y₁) (rightRun : Trace x₂ b y₂) :
    Trace (addEffect x₁ x₂) c (addEffect y₁ y₂) := by
  induction order generalizing x₁ y₁ x₂ y₂ with
  | nil =>
    have safe j := Int.add_nonneg (leftRun.start_nonneg j) (rightRun.start_nonneg j)
    cases leftRun
    cases rightRun
    exact .nil safe
  | @left a b c u h ih =>
    have safe j := Int.add_nonneg (leftRun.start_nonneg j) (rightRun.start_nonneg j)
    cases leftRun with
    | cons _ rest =>
      apply Trace.cons safe
      change Trace (addEffect (addEffect x₁ x₂) u) c (addEffect y₁ y₂)
      have swap : addEffect (addEffect x₁ x₂) u = addEffect (addEffect x₁ u) x₂ := by
        funext j
        simp only [addEffect]
        omega
      rw [swap]
      exact ih rest rightRun
  | @right a b c u h ih =>
    have safe j := Int.add_nonneg (leftRun.start_nonneg j) (rightRun.start_nonneg j)
    cases rightRun with
    | cons _ rest =>
      apply Trace.cons safe
      change Trace (addEffect (addEffect x₁ x₂) u) c (addEffect y₁ y₂)
      have swap : addEffect (addEffect x₁ x₂) u = addEffect x₁ (addEffect x₂ u) := by
        funext j
        simp [addEffect,Int.add_assoc]
      rw [swap]
      exact ih leftRun rest

def mergeAtPorts (a b : List (List α)) : List (List α) :=
  List.zipWith (· ++ ·) a b

theorem mergeAtPorts_length (a b : List (List α)) (same : a.length = b.length) :
    (mergeAtPorts a b).length = a.length := by
  simp [mergeAtPorts,same]

theorem mergeAtPorts_inOrder (a b : List (List α)) (same : a.length = b.length) :
    InOrderMerge a.flatten b.flatten (mergeAtPorts a b).flatten := by
  induction a generalizing b with
  | nil =>
    have zero : b.length = 0 := same.symm
    have eb := List.length_eq_zero_iff.mp zero
    subst b
    exact .nil
  | cons u a ih =>
    cases b with
    | nil => simp at same
    | cons w b =>
      simp only [List.length_cons] at same
      simpa [mergeAtPorts] using (InOrderMerge.ordered u w).append (ih b (by omega))

/-- A prefix of the second source has occurred by some prefix of the
    merged word. The part already read from the first source is also a prefix. -/
theorem InOrderMerge.prefix_right {a b c : List α} (order : InOrderMerge a b c)
    (u v : List α) (cut : b = u++v) :
    ∃ pre post pref rest,
      a = pre++post ∧ c = pref++rest ∧ InOrderMerge pre u pref ∧ InOrderMerge post v rest := by
  induction order generalizing u v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp cut.symm
    exact ⟨[],[],[],[],rfl,rfl,.nil,.nil⟩
  | @left a b c x order ih =>
    obtain ⟨pre,post,pref,rest,eqA,eqC,first,last⟩ := ih u v cut
    exact ⟨x::pre,post,x::pref,rest,by rw [eqA];rfl,by rw [eqC];rfl,.left first,last⟩
  | @right a b c x order ih =>
    cases u with
    | nil =>
      have eq : x::b = v := cut
      subst v
      exact ⟨[],a,[],x::c,rfl,rfl,.nil,.right order⟩
    | cons y u =>
      obtain ⟨eqHead,eqTail⟩ := List.cons.inj cut
      subst y
      obtain ⟨pre,post,pref,rest,eqA,eqC,first,last⟩ := ih u v eqTail
      exact ⟨pre,post,x::pref,rest,eqA,by rw [eqC];rfl,.right first,last⟩

end AckermannBVASS
