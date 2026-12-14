import MenuSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank Scheme

def menuBound (k s : Nat) := (s+1)^(budget 2 k s)*((s+1)^(budget 2 k s))

def GoodMenu (s u : Nat) {L : LinearChart n} {a : Atom n} (pkg : Package a L) :=
  ∀ N ≤ s, ∀ h, (pkg.make N h).val.length ≤ u

def GoodMenus (s u : Nat) {L : LinearChart n} {A : List (Atom n)} (ps : Packs L A) :=
  ∀ N ≤ s, ∀ h, ∀ M ∈ (ps.collect L N A h).val, M.length ≤ u

theorem rule_menu : ∃ k, ∀ {n s} (a : Atom n) (L : LinearChart n)
    (inc : ∀ x, L.holds x → (rule a).guard.holds x) {pkg : Package a L},
    (rule a).split L inc = .inr pkg → FitsInput [a] L.2 s → norm L.1 ≤ s →
    GoodMenu s (menuBound k s) pkg := by
  obtain ⟨k,g⟩ := ceiling_size
  refine ⟨k,?_⟩
  intro n s a L inc pkg e per base
  obtain ⟨⟨d,V,p,q,i,j⟩,r,rank⟩ := a
  have v : d + PlaneRank.size V ≤ s := per.graphs _ List.mem_cons_self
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
        exact menu_size _ _ N h (by omega) (g p q i j per base small (by omega) (by omega))
      contradiction
    contradiction
  simp only [conn] at e
  contradiction

theorem select_menu : ∃ k, ∀ {n s} {L : LinearChart n} {A : List (Atom n)}
    (inc : Admits A L) {ps : Packs L A}, select L A inc = .inr ps →
    FitsInput A L.2 s → norm L.1 ≤ s → GoodMenus s (menuBound k s) ps := by
  obtain ⟨k,g⟩ := rule_menu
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

theorem combos (M : List (List α)) (h : ∀ m ∈ M, m.length ≤ b) :
    (combinationMenu M).length ≤ b^M.length := by
  induction M with
  | nil => simp [combinationMenu]
  | cons m M ih =>
    rw [combinationMenu,List.length_cons,Nat.pow_succ,Nat.mul_comm]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (h m List.mem_cons_self))
    apply flat_bound
    intro a; rw [List.length_map]
    exact ih (fun t u => h t (List.mem_cons_of_mem _ u))

theorem collected {L : LinearChart n} {A : List (Atom n)} (ps : Packs L A)
    (h : tests A (L.advance N).1) :
    (ps.collect L N A h).val.length = A.length := by
  induction ps with
  | nil => rfl
  | cons pkg ps ih =>
    rw [Packs.collect]
    exact congrArg Nat.succ (ih _)

theorem deep_size {L : LinearChart n} {A : List (Atom n)} (ps : Packs L A)
    (h : GoodMenus s u ps) (l : (ps.deep L A).val.1 ≤ s) :
    (ps.deep L A).val.2.length ≤ u^A.length := by
  unfold Packs.deep
  dsimp only
  unfold chartColours
  dsimp only
  rw [List.length_map,List.length_map,List.length_attach]
  have m := h _ l (anchor L A ps.ready).property
  exact Nat.le_trans (combos _ m) (Nat.le_of_eq (congrArg (fun x => u^x) (collected ps _)))

theorem deep_cost : ∃ k, ∀ {n s} {L : LinearChart n} {A : List (Atom n)}
    (inc : Admits A L) {ps : Packs L A}, select L A inc = .inr ps →
    FitsInput A L.2 s → norm L.1 ≤ s → A.length ≤ s → (ps.deep L A).val.1 ≤ s →
    (ps.deep L A).val.2.length ≤ budget 2 k s := by
  obtain ⟨k,g⟩ := select_menu
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have b : Elementary id (fun s => budget 2 k s) := ⟨_,fun _ => Nat.le_refl _⟩
  have a : Elementary id (fun s => (menuBound k s+1)^s) := by unfold menuBound; elem_nat
  obtain ⟨i,h⟩ := a
  refine ⟨i,?_⟩
  intro n s L A inc ps e per base len l
  exact Nat.le_trans (deep_size ps (g inc e per base) l)
    (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ _) _)
      (Nat.le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) len) (h s)))
end AckermannBVASS.Joint.Effective.Geometric
