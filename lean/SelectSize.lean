import FailureSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme PlaneRank Eliminate

def RowLimit (k : Nat) := ∀ {s d} {V : OrdinaryVASS d}, d ≤ s → PlaneRank.size V ≤ s →
    ∀ h ∈ DualBasis.rows V.generators, ∀ j, (h.val j).natAbs ≤ budget 2 k s

def choiceSize (k s : Nat) :=
  storeCount s+storeSize s+tagSize s (tagTotal s (budget 2 k s))+1

theorem choice_elem (k : Nat) : Elementary id (choiceSize k) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have b : Elementary id (fun s => budget 2 k s) := ⟨k,fun _ => Nat.le_refl _⟩
  have c : Elementary id storeCut := by unfold storeCut; elem_nat
  have t : Elementary id (fun s => tagTotal s (budget 2 k s)) := by unfold tagTotal; elem_nat
  unfold choiceSize storeCount storeSize tagSize
  dsimp only
  elem_nat

theorem classify_size {V : OrdinaryVASS d} {p q : Fin V.states}
    {i j : Fin d → Fin n} {L : LinearChart n} {g : Effect d}
    (ok : Rank V r) (conn : Strong V) (ins : Inside V.generators i j g L)
    {z : Reduction (atom V ok p q i j) L.holds}
    (e : classify ok conn ins = .inl z) (hd : d ≤ D) (ds : d ≤ s) (v : PlaneRank.size V ≤ s)
    (base : norm L.1 ≤ s) (rows : RowLimit k) :
    SplitSize D (choiceSize k s) (choiceSize k s) z.val := by
  unfold classify at e
  dsimp only at e
  split at e
  · rename_i h m
    cases e
    have row := rows ds v h (List.mem_filter.mp (List.mem_of_mem_head? m)).1
    apply SplitSize.up (grade_size _ _ _ _ hd ds v base row) <;> unfold choiceSize <;> omega
  contradiction

theorem rule_size (a : Atom n) (L : LinearChart n) (ok : Normal a)
    (inc : ∀ x, L.holds x → (rule a).guard.holds x)
    {z : Reduction a L.holds} (e : (rule a).split L inc = .inl z)
    (hd : a.test.dimension ≤ D) (ds : a.test.dimension ≤ s) (v : PlaneRank.size a.test.vass ≤ s)
    (base : norm L.1 ≤ s) (rows : RowLimit k) :
    SplitSize D (choiceSize k s) (choiceSize k s) z.val := by
  obtain ⟨⟨d,V,p,q,i,j⟩,r,rank⟩ := a
  have c : strong V = true := (strong_spec V).mpr ok.2.2.1
  have rev : PlaneRank.size V.reversed ≤ s := by
    change PlaneRank.size V ≤ s at v
    unfold PlaneRank.size at *
    rw [reverse_W]
    simpa [OrdinaryVASS.reversed] using v
  unfold rule make at inc e
  dsimp only at inc e
  simp only [c,↓reduceDIte] at inc e
  split at e
  · split at e
    · split at e
      · rename_i u g
        cases e
        exact classify_size _ _ _ g hd ds v base rows
      contradiction
    · cases e
      apply SplitSize.up (failure_size _ _ _ _ _ _ _ _ _ hd ds rev base) <;> unfold choiceSize <;> omega
  · cases e
    apply SplitSize.up (failure_size _ _ _ _ _ _ _ _ _ hd ds v base) <;> unfold choiceSize <;> omega

theorem select_size : ∃ k, ∀ {n D s} {L : LinearChart n} {A : List (Atom n)}
    (_ok : ∀ a ∈ A, Normal a) (inc : Admits A L) {z : Split L A},
    select L A inc = .inl z → Initial D s A → D ≤ s → norm L.1 ≤ s →
    SplitSize D (budget 2 k s) (budget 2 k s) z.lower.val := by
  obtain ⟨i,h⟩ := row_bound
  obtain ⟨k,b⟩ := choice_elem i
  refine ⟨k,?_⟩
  intro n D s L A ok inc z e g ds base
  unfold Admits at inc
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rw [select] at e
    split at e
    · rename_i r m
      cases e
      obtain ⟨hd,v⟩ := g a List.mem_cons_self
      exact (rule_size _ _ (ok a List.mem_cons_self) _ m hd (Nat.le_trans hd ds) v base h).up (b s) (b s)
    · split at e
      · contradiction
      · rename_i u m
        cases e
        exact ih (fun _ t => ok _ (List.mem_cons_of_mem _ t)) _ m
          (fun _ t => g _ (List.mem_cons_of_mem _ t))
end AckermannBVASS.Joint.Effective.Geometric
