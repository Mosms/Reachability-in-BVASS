import EffectiveMenu
namespace AckermannBVASS.Joint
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

def chartColours (L : LinearChart n) (N : Nat) (ts : List (ChartTest n))
    (anchor : chartSolution L ts (L.advance N).1) (eventual : ∀ t ∈ ts, t.Eventual L)
    (menus : List (List (ProjectedBatch (L.advance N).1)))
    (same : Pointwise (fun t menu => ∀ a ∈ menu, a.matches t) ts menus)
    (deep : Vec n → Prop) (inside : ∀ x, deep x → (L.advance N).holds x)
    (full : ∀ x, deep x → ∀ menu ∈ menus, ∃ a ∈ menu, a.colour.member (project a.select x)) :
    {colours : List (TailColour (chartSolution L ts)) //
      ∀ x, deep x → ∃ colour ∈ colours, colour.member x} := by
  let toColour := fun a : {a // a ∈ combinationMenu menus} =>
    chartBatchColour L N ts anchor eventual a.val (fun _ accepts =>
      menu_accepts (mem_menus a.property) same accepts)
  refine ⟨(combinationMenu menus).attach.map toColour,?_⟩
  intro x hx
  obtain ⟨cs,hcs,batches,_⟩ := select_menus menus _ (full x hx)
  exact ⟨toColour ⟨cs,hcs⟩,List.mem_map.mpr ⟨⟨cs,hcs⟩,by simp,rfl⟩,inside x hx,batches⟩


inductive Packs (L : LinearChart n) : List (Atom n) → Type where
  | nil : Packs L []
  | cons : Package a L → Packs L A → Packs L (a::A)

theorem Packs.ready (h : Packs L A) : ∀ a ∈ A, Ready a L := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro b hb
    rcases List.mem_cons.mp hb with rfl | m
    · exact a.ready
    · exact ih b m

def Packs.collect (L : LinearChart n) (N : Nat) (A : List (Atom n)) (h : Packs L A)
    (start : tests A (L.advance N).1) :
    {M : List (List (ProjectedBatch (L.advance N).1)) //
      Pointwise (fun t menu => ∀ c ∈ menu, c.matches t) (A.map Atom.check) M ∧
      ∀ x, Deep L N A x → ∀ m ∈ M, ∃ c ∈ m, c.colour.member (project c.select x)} := by
  match h with
  | .nil => exact ⟨[],.nil,by simp⟩
  | @Packs.cons _ _ a A P ps =>
    let z := P.make N (start _ List.mem_cons_self)
    let t := Packs.collect L N _ ps (fun b m => start b (List.mem_cons_of_mem _ m))
    refine ⟨z.val::t.val,.cons z.property.1 t.property.1,?_⟩
    rintro x ⟨h,g⟩ l mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact z.property.2 x h (g _ List.mem_cons_self)
    exact t.property.2 x ⟨h,fun b e => g b (List.mem_cons_of_mem _ e)⟩ l hm

def Packs.deep (L : LinearChart n) (A : List (Atom n)) (h : Packs L A) :
    {z : Nat × List (TailColour (chart L A)) //
      ∀ x, Deep L z.1 A x → ∃ c ∈ z.2, c.member x} := by
  let a := anchor L A h.ready
  let N := a.val
  let M := h.collect L N A a.property
  have start : chartSolution L (A.map Atom.check) (L.advance N).1 := by
    rw [chart_iff]; exact ⟨Dimension.atStep L N,a.property⟩
  have eventual : ∀ t ∈ A.map Atom.check, t.Eventual L := by
    intro t ht
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp ht
    exact (h.ready b m).1
  have inside (x) (e : Deep L N A x) : (L.advance N).holds x := by
    have g := e.1
    rw [advance] at g
    exact LinearChart.advance_subset _ 2 g
  let z := chartColours L N _ start eventual M.val M.property.1 _ inside M.property.2
  have inc (x) (g : chartSolution L (A.map Atom.check) x) : chart L A x := by
    rwa [chart_iff] at g
  refine ⟨(N,z.val.map (fun c => c.mono inc)),?_⟩
  intro x hx
  obtain ⟨c,m,hc⟩ := z.property x hx
  exact ⟨_,List.mem_map.mpr ⟨c,m,rfl⟩,hc⟩
end AckermannBVASS.Joint
