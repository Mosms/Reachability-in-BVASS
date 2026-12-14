import BatchSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

theorem package_mod : ∃ k, ∀ {n s d} {V : OrdinaryVASS d} {p q : Fin V.states}
    {i j : Fin d → Fin n} {L : LinearChart n} {ret} {r} (ok : Rank V r)
    (good : Open V p q i j L ret) (N : Nat)
    (anchor : (atom V ok p q i j).test.holds (L.advance N).1),
    FitsInput [atom V ok p q i j] L.2 s → norm L.1 ≤ s → N ≤ s →
    ∀ c ∈ ((package ok good).make N anchor).val, c.colour.modulus ≤ budget 2 k s := by
  obtain ⟨i₀,h⟩ := ceiling_size
  obtain ⟨j₀,g⟩ := batch_cost
  refine ⟨i₀+j₀,?_⟩
  intro n s d V p q i j L ret r ok good N anchor per base small c m
  have v : d+PlaneRank.size V ≤ s := per.graphs _ List.mem_cons_self
  have le := h p q i j per base small (by omega) (by omega)
  have u := grow 2 i₀ s
  unfold package at m
  dsimp only at m
  obtain ⟨w,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨ports,a,rfl⟩ := List.mem_map.mp m
  obtain ⟨l,t⟩ := (words_spec ..).mp (List.mem_filter.mp w.property).1
  have pl := ((boundedWords_correct ..).mp a).1
  unfold budget; rw [iterate_add]
  exact g ok good anchor _ ports (per.up u) (Nat.le_trans base u) (Nat.le_trans small u) t
    (Nat.le_trans l le) (Nat.le_trans pl le)

def ModMenu (s u : Nat) {L : LinearChart n} {a : Atom n} (pkg : Package a L) :=
  ∀ N ≤ s, ∀ h, ∀ c ∈ (pkg.make N h).val, c.colour.modulus ≤ u

def ModMenus (s u : Nat) {L : LinearChart n} {A : List (Atom n)} (ps : Packs L A) :=
  ∀ N ≤ s, ∀ h, ∀ M ∈ (ps.collect L N A h).val, ∀ c ∈ M, c.colour.modulus ≤ u

theorem rule_mod : ∃ k, ∀ {n s} (a : Atom n) (L : LinearChart n)
    (inc : ∀ x, L.holds x → (rule a).guard.holds x) {pkg : Package a L},
    (rule a).split L inc = .inr pkg → FitsInput [a] L.2 s → norm L.1 ≤ s →
    ModMenu s (budget 2 k s) pkg := by
  obtain ⟨k,g⟩ := package_mod
  refine ⟨k,?_⟩
  intro n s a L inc pkg e per base
  obtain ⟨⟨d,V,p,q,i,j⟩,r,rank⟩ := a
  unfold rule make at inc e
  dsimp only at inc e
  by_cases conn : strong V = true
  · simp only [conn,↓reduceDIte] at inc e
    split at e
    · split at e
      · split at e
        · contradiction
        cases e
        intro N small h
        exact g rank _ N h per base small
      contradiction
    contradiction
  simp only [conn] at e
  contradiction

theorem select_mod : ∃ k, ∀ {n s} {L : LinearChart n} {A : List (Atom n)}
    (inc : Admits A L) {ps : Packs L A}, select L A inc = .inr ps →
    FitsInput A L.2 s → norm L.1 ≤ s → ModMenus s (budget 2 k s) ps := by
  obtain ⟨k,g⟩ := rule_mod
  refine ⟨k,?_⟩
  intro n s L A inc ps e per base
  unfold Admits at inc
  induction A with
  | nil =>
    rw [select] at e; cases e
    intro N l h M m
    simp [Packs.collect] at m
  | cons a A ih =>
    rw [select] at e
    split at e
    · contradiction
    rename_i pkg sel
    split at e
    · rename_i child eq
      cases e
      have one : FitsInput [a] L.2 s := ⟨by
        intro x m
        obtain rfl := List.mem_singleton.mp m
        exact per.graphs _ List.mem_cons_self,per.length,per.periods⟩
      have rest : FitsInput A L.2 s := ⟨fun x m => per.graphs _ (List.mem_cons_of_mem _ m),
        per.length,per.periods⟩
      intro N l h M m
      rw [Packs.collect] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact g a L _ sel one base _ l _
      exact ih _ eq rest N l _ _ m
    contradiction


theorem combo_mod {x : Vec n} (M : List (List (ProjectedBatch x)))
    (h : ∀ m ∈ M, ∀ a ∈ m, a.colour.modulus ≤ b)
    {t : List (ProjectedBatch x)} (g : t ∈ combinationMenu M) : jointModulus t ≤ b^M.length := by
  induction M generalizing t with
  | nil =>
    have : t = [] := by simpa [combinationMenu] using g
    subst t; exact Nat.le_refl _
  | cons m M ih =>
    obtain ⟨a,u,v⟩ := List.mem_flatMap.mp g
    obtain ⟨w,l,rfl⟩ := List.mem_map.mp v
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul (h m List.mem_cons_self _ u) (ih (fun _ e => h _ (List.mem_cons_of_mem _ e)) l)

def Fields (b : Nat) {X : Vec n → Prop} (c : TailColour X) :=
  c.modulus ≤ b ∧ norm c.base ≤ b ∧ c.periods.length ≤ b ∧ ∀ p ∈ c.periods, norm p ≤ b

theorem Fields.up {X : Vec n → Prop} {c : TailColour X} (h : Fields b c) (le : b ≤ u) : Fields u c :=
  ⟨Nat.le_trans h.1 le,Nat.le_trans h.2.1 le,Nat.le_trans h.2.2.1 le,
    fun _ m => Nat.le_trans (h.2.2.2 _ m) le⟩

theorem deep_fields : ∃ k, ∀ {n s} {L : LinearChart n} {A : List (Atom n)}
    (inc : Admits A L) {ps : Packs L A}, select L A inc = .inr ps →
    FitsInput A L.2 s → norm L.1 ≤ s → A.length ≤ s → (ps.deep L A).val.1 ≤ s →
    ∀ c ∈ (ps.deep L A).val.2, Fields (budget 2 k s) c := by
  obtain ⟨k,g⟩ := select_mod
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have b : Elementary id (fun s => budget 2 k s) := ⟨_,fun _ => Nat.le_refl _⟩
  have r : Elementary id (fun s => (budget 2 k s+1)^s+(s+s*(s*s))) := by elem_nat
  obtain ⟨i,h⟩ := r
  refine ⟨i,?_⟩
  intro n s L A inc ps e per base len l c m
  let a := anchor L A ps.ready
  have u := g inc e per base a.val l a.property
  have le : (budget 2 k s+1)^s+(s+s*(s*s)) ≤ budget 2 i s := h s
  simp only [Packs.deep,chartColours,List.mem_map] at m
  obtain ⟨_,⟨y,_,rfl⟩,rfl⟩ := m
  have z := combo_mod _ u y.property
  rw [collected] at z
  have q : (budget 2 k s)^A.length ≤ (budget 2 k s+1)^s := Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ (budget 2 k s)) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) len)
  have high : norm (L.advance a.val).1 ≤ s+s*(s*s) :=
    norm_upper _ (fun t => Nat.add_le_add (Nat.le_trans (norm_covers _ t) base)
      (Nat.mul_le_mul l (period_bound per _)))
  exact ⟨Nat.le_trans z (Nat.le_trans q (by omega)),Nat.le_trans high (by omega),
    Nat.le_trans per.length (by omega),fun _ m => Nat.le_trans (per.periods _ m) (by omega)⟩
end AckermannBVASS.Joint.Effective.Geometric
