import AckermannBVASS.ColourOperations

namespace AckermannBVASS

structure ChartTest (n : Nat) where
  variables : Nat
  select : Fin variables → Fin n
  accepts : Vec variables → Prop

def ChartTest.holds (t : ChartTest n) (x : Vec n) : Prop := t.accepts (project t.select x)

def chartSolution (L : LinearChart n) (ts : List (ChartTest n)) (x : Vec n) : Prop :=
  L.holds x ∧ ∀ t ∈ ts, t.holds x

theorem project_linear (sel : Fin k → Fin d) {b x : Vec d} {P : List (Vec d)}
    (h : Linear b P x) : Linear (project sel b) (P.map (project sel)) (project sel x) :=
  (linear_project_iff ..).mpr ⟨x,h,rfl⟩

theorem project_positive (sel : Fin k → Fin d) {P : List (Vec d)} {w : Vec d}
    (h : PositiveDirection P w) : PositiveDirection (P.map (project sel)) (project sel w) :=
  (positiveDirection_project_iff ..).mpr ⟨w,h,rfl⟩

theorem LinearChart.advance_subset (L : LinearChart d) (N : Nat) {x : Vec d}
    (h : (L.advance N).holds x) : L.holds x := by
  change Linear (add L.1 (nsmul N (periodSum L.2))) L.2 x at h
  obtain ⟨c,eq⟩ := h
  refine ⟨fun i => N*1 + c i,?_⟩
  rw [monoidSum_add,monoidSum_mul]
  rw [eq]
  funext j
  simp [periodSum,add,Nat.add_assoc]

theorem Linear.ray {b x : Vec d} {P : List (Vec d)} {w : Vec d}
    (initial : Linear b P x) (direction : PositiveDirection P w) (n : Nat) :
    Linear b P (add x (nsmul n w)) := by
  obtain ⟨a,rfl⟩ := initial
  obtain ⟨v,_,rfl⟩ := direction
  refine ⟨fun j => a j+n*v j,?_⟩
  rw [monoidSum_add,monoidSum_mul]
  funext j
  simp [add,Nat.add_assoc]

def ChartTest.Eventual (t : ChartTest n) (L : LinearChart n) : Prop :=
  ∀ x w, Linear (project t.select L.1) (L.2.map (project t.select)) x →
    PositiveDirection (L.2.map (project t.select)) w →
    ∃ N : Nat, ∀ k ≥ N, t.accepts (add x (nsmul k w))

theorem common_chart_tail (L : LinearChart n) (ts : List (ChartTest n))
    (eventual : ∀ t ∈ ts, t.Eventual L) (x w : Vec n)
    (initial : L.holds x) (direction : PositiveDirection L.2 w) :
    ∃ N : Nat, ∀ k ≥ N, chartSolution L ts (add x (nsmul k w)) := by
  have across : ∃ N : Nat, ∀ k ≥ N, ∀ t ∈ ts, t.holds (add x (nsmul k w)) := by
    induction ts with
    | nil => exact ⟨0,by simp⟩
    | cons t ts ih =>
      obtain ⟨a,ht⟩ := eventual t (by simp) (project t.select x) (project t.select w)
        (project_linear t.select initial) (project_positive t.select direction)
      obtain ⟨b,hr⟩ := ih (fun r h => eventual r (by simp [h]))
      refine ⟨max a b,?_⟩
      intro k hk r mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ht k (Nat.le_trans (Nat.le_max_left ..) hk)
      · exact hr k (Nat.le_trans (Nat.le_max_right ..) hk) r tail
  obtain ⟨N,h⟩ := across
  exact ⟨N,fun k hk => ⟨Linear.ray initial direction k,h k hk⟩⟩

theorem common_chart_anchor (L : LinearChart n) (ts : List (ChartTest n))
    (eventual : ∀ t ∈ ts, t.Eventual L) :
    ∃ N, chartSolution L ts (L.advance N).1 := by
  have atBase : L.holds L.1 := by
    refine ⟨fun _ => 0,?_⟩
    rw [monoidSum_zero]
    funext j
    simp [add,zero]
  have dir : PositiveDirection L.2 (periodSum L.2) := ⟨fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩
  obtain ⟨N,h⟩ := common_chart_tail L ts eventual _ _ atBase dir
  exact ⟨N,h N (Nat.le_refl _)⟩

def ProjectedBatch.matches {b : Vec n} (c : ProjectedBatch b) (t : ChartTest n) : Prop :=
  ∀ x, c.accepts (project c.select x) ↔ t.holds x

def combinationMenu (menus : List (List α)) : List (List α) :=
  match menus with
  | [] => [[]]
  | menu::menus => menu.flatMap fun a => (combinationMenu menus).map (a :: ·)

private theorem select_menus (menus : List (List α)) (P : α → Prop)
    (full : ∀ m ∈ menus, ∃ a ∈ m, P a) :
    ∃ cs ∈ combinationMenu menus, (∀ a ∈ cs, P a) ∧ Pointwise (fun m a => a ∈ m) menus cs := by
  induction menus with
  | nil => exact ⟨[],by simp [combinationMenu],by simp,.nil⟩
  | cons m ms ih =>
    obtain ⟨a,mem,h⟩ := full m (by simp)
    obtain ⟨cs,ins,all,witness⟩ := ih (fun y hy => full y (by simp [hy]))
    refine ⟨a::cs,List.mem_flatMap.mpr ⟨a,mem,List.mem_map.mpr ⟨cs,ins,rfl⟩⟩,?_,.cons mem witness⟩
    intro y hy
    exact (List.mem_cons.mp hy).elim (fun eq => eq.symm ▸ h) (all y)

private theorem mem_menus {menus : List (List α)} {cs : List α}
    (h : cs ∈ combinationMenu menus) : Pointwise (fun m a => a ∈ m) menus cs := by
  induction menus generalizing cs with
  | nil =>
    have e : cs = [] := by simpa [combinationMenu] using h
    cases e
    exact .nil
  | cons m ms ih =>
    obtain ⟨a,mem,hs⟩ := List.mem_flatMap.mp h
    obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hs
    exact .cons mem (ih ht)

private theorem menu_accepts {b : Vec n} {ts : List (ChartTest n)}
    {menus : List (List (ProjectedBatch b))} {cs : List (ProjectedBatch b)}
    (witness : Pointwise (fun m a => a ∈ m) menus cs)
    (same : Pointwise (fun t m => ∀ a ∈ m, a.matches t) ts menus)
    {x : Vec n} (accepts : JointAccepts cs x) : ∀ t ∈ ts, t.holds x := by
  induction same generalizing cs with
  | nil => simp
  | @cons t m ts ms matching _ ih =>
    cases witness with
    | cons member child =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      · exact ((matching _ member) x).mp (accepts _ (by simp))
      · exact ih child (fun a ha => accepts a (by simp [ha])) r hr

private theorem fixedChart_combines {L : LinearChart n} {xs : List (Vec n)}
    (inside : ∀ x ∈ xs, L.holds x) (pos : 0 < xs.length) : L.holds (combineAt L.1 xs) :=
  (linearColour L.1 L.2 L.holds (fun _ h => h)).combination xs inside pos (Nat.one_dvd _)

def chartBatchColour (L : LinearChart n) (N : Nat) (ts : List (ChartTest n))
    (anchor : chartSolution L ts (L.advance N).1) (eventual : ∀ t ∈ ts, t.Eventual L)
    (cs : List (ProjectedBatch (L.advance N).1))
    (compatible : ∀ x, JointAccepts cs x → ∀ t ∈ ts, t.holds x) :
    TailColour (chartSolution L ts) where
  base := (L.advance N).1
  base_mem := anchor
  modulus := jointModulus cs
  modulus_pos := jointModulus_pos cs
  member := fun x => (L.advance N).holds x ∧ JointMember cs x
  dominates_base := fun _ h => dominates_linear_base h.1
  combination := by
    intro xs all pos dvd
    have chart := fixedChart_combines (L := L.advance N) (fun x hx => (all x hx).1) pos
    have tests := joint_combination (fun x hx => (all x hx).2) pos dvd
    exact ⟨L.advance_subset N chart,compatible _ tests⟩
  periods := L.2
  in_linear := fun _ h => h.1
  tail := fun x w inside dir => common_chart_tail L ts eventual x w (L.advance_subset N inside) dir

theorem joint_chart_colours (L : LinearChart n) (N : Nat) (ts : List (ChartTest n))
    (anchor : chartSolution L ts (L.advance N).1) (eventual : ∀ t ∈ ts, t.Eventual L)
    (menus : List (List (ProjectedBatch (L.advance N).1)))
    (same : Pointwise (fun t menu => ∀ a ∈ menu, a.matches t) ts menus)
    (deep : Vec n → Prop) (inside : ∀ x, deep x → (L.advance N).holds x)
    (full : ∀ x, deep x → ∀ menu ∈ menus, ∃ a ∈ menu, a.colour.member (project a.select x)) :
    ∃ colours : List (TailColour (chartSolution L ts)),
      ∀ x, deep x → ∃ colour ∈ colours, colour.member x := by
  let toColour := fun a : {a // a ∈ combinationMenu menus} =>
    chartBatchColour L N ts anchor eventual a.val (fun _ accepts =>
      menu_accepts (mem_menus a.property) same accepts)
  refine ⟨(combinationMenu menus).attach.map toColour,?_⟩
  intro x hx
  obtain ⟨cs,hcs,batches,_⟩ := select_menus menus _ (full x hx)
  exact ⟨toColour ⟨cs,hcs⟩,List.mem_map.mpr ⟨⟨cs,hcs⟩,by simp,rfl⟩,inside x hx,batches⟩

end AckermannBVASS
