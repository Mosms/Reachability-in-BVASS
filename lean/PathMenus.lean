import PathDomain

namespace AckermannBVASS.Joint

def Atom.check (a : Atom n) : ChartTest n := ⟨n,id,a.test.holds⟩

def Deep (L : LinearChart n) (N : Nat) (A : List (Atom n)) (x : Vec n) :=
  (L.advance (N+2)).holds x ∧ tests A x

def Menu (a : Atom n) (L : LinearChart n) :=
  ∀ N, a.test.holds (L.advance N).1 →
    ∃ menu : List (ProjectedBatch (L.advance N).1),
      (∀ c ∈ menu, c.matches a.check) ∧
      ∀ x, (L.advance (N+2)).holds x → a.test.holds x →
        ∃ c ∈ menu, c.colour.member (project c.select x)

def Ready (a : Atom n) (L : LinearChart n) :=
  a.check.Eventual L ∧ Menu a L

theorem menus (L : LinearChart n) (N : Nat) (A : List (Atom n))
    (good : ∀ a ∈ A, Ready a L) (start : tests A (L.advance N).1) :
    ∃ M : List (List (ProjectedBatch (L.advance N).1)),
      Pointwise (fun t menu => ∀ c ∈ menu, c.matches t) (A.map Atom.check) M ∧
      ∀ x, Deep L N A x → ∀ m ∈ M, ∃ c ∈ m, c.colour.member (project c.select x) := by
  induction A with
  | nil => exact ⟨[],.nil,by simp⟩
  | cons a A ih =>
    obtain ⟨m,eq,cover⟩ := (good _ List.mem_cons_self).2 N (start _ List.mem_cons_self)
    obtain ⟨M,same,full⟩ := ih (fun b h => good b (List.mem_cons_of_mem _ h))
      (fun b h => start b (List.mem_cons_of_mem _ h))
    refine ⟨m::M,.cons eq same,?_⟩
    rintro x ⟨h,t⟩ l mem
    rcases List.mem_cons.mp mem with rfl | hm
    · exact cover x h (t _ List.mem_cons_self)
    exact full x ⟨h,fun b e => t b (List.mem_cons_of_mem _ e)⟩ l hm

theorem chart_iff (L : LinearChart n) (A : List (Atom n)) :
    chartSolution L (A.map Atom.check) = chart L A := by
  funext x
  simp only [chartSolution,List.forall_mem_map,chart,tests]
  rfl

theorem advance (L : LinearChart n) (N : Nat) :
    L.advance (N+2) = (L.advance N).advance 2 := by
  refine Prod.ext ?_ rfl
  funext j
  simp [LinearChart.advance,add,nsmul,Nat.add_mul,Nat.add_assoc]

theorem deep (L : LinearChart n) (A : List (Atom n)) (good : ∀ a ∈ A, Ready a L) :
    ∃ N, ∃ C : List (TailColour (chart L A)), ∀ x, Deep L N A x → ∃ c ∈ C, c.member x := by
  have eventual : ∀ t ∈ A.map Atom.check, t.Eventual L := by
    intro t ht
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp ht
    exact (good a m).1
  obtain ⟨N,start⟩ := common_chart_anchor L _ eventual
  have ok := start
  rw [chart_iff] at ok
  obtain ⟨M,same,full⟩ := menus L N A good ok.2
  have inside (x) (h : Deep L N A x) : (L.advance N).holds x := by
    have e := h.1
    rw [advance] at e
    exact LinearChart.advance_subset _ 2 e
  have got := joint_chart_colours L N _ start eventual M same _ inside full
  rw [chart_iff] at got
  exact ⟨N,got⟩

end AckermannBVASS.Joint
