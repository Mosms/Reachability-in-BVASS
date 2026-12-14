import PathMenus

namespace AckermannBVASS.Joint

def Gate (a : Atom n) (P : Presburger n) :=
  (∀ x, a.test.holds x → P.holds x) ∧
    ∀ L : LinearChart n, (∀ x, L.holds x → P.holds x) → Reduce a L.holds ∨ Ready a L

def Gates := ∀ {n}, ∀ a : Atom n, ∃ P, Gate a P

theorem chartSolve (L : LinearChart n) (A : List (Atom n)) (ih : Earlier (A.map Atom.level))
    (localCases : ∀ U : LinearChart n, (∀ x, U.holds x → L.holds x) →
      ∀ a ∈ A, Reduce a U.holds ∨ Ready a U) : Solved (chart L A) := by
  by_cases split : ∃ a ∈ A, Reduce a L.holds
  · exact smaller L A ih split
  have ready (a) (m : a ∈ A) : Ready a L :=
    (localCases L (fun _ h => h) a m).resolve_left (fun h => split ⟨a,m,h⟩)
  obtain ⟨N,C,cover⟩ := deep L A ready
  let rest := LinearChart.shallow (N+2) L.1 L.2
  have solved : Solved (fun x => ∃ U ∈ rest, chart U A x) := by
    apply union rest (fun U => chart U A) _ (fun _ => Iff.rfl)
    intro U mem
    have incl := (LinearChart.shallow_correct _ _ _ mem).2
    exact chartSolve U A ih (fun B sub => localCases B (fun x h => incl x (sub _ h)))
  obtain ⟨F⟩ := solved
  have inc (x) : (∃ U ∈ rest, chart U A x) → chart L A x := by
    rintro ⟨U,mem,h,t⟩
    exact ⟨(LinearChart.shallow_correct _ _ _ mem).2 _ h,t⟩
  refine ⟨⟨C ++ F.colours.map (fun c => c.mono inc),?_⟩⟩
  rintro x ⟨h,t⟩
  rcases L.deep_or_shallow (N+2) h with e | ⟨U,mem,ok⟩
  · obtain ⟨c,m,hc⟩ := cover x ⟨e,t⟩
    exact ⟨c,List.mem_append_left _ m,hc⟩
  obtain ⟨c,m,hc⟩ := F.covers x ⟨U,mem,ok,t⟩
  exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩),hc⟩
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ mem).1

theorem step (gates : Gates) (P : Presburger n) (A : List (Atom n))
    (ih : Earlier (A.map Atom.level)) : Solved (solution P A) := by
  let G := fun a : Atom n => Classical.choose (gates a)
  have spec (a : Atom n) : Gate a (G a) := Classical.choose_spec (gates a)
  let Q := P.and (.all (A.map G))
  let S := Charts.arith Q
  have eq (x) : S.holds x ↔ P.holds x ∧ ∀ a ∈ A, (G a).holds x := by
    simp only [S,Charts.correct,Q,Presburger.holds,Presburger.all_correct,List.forall_mem_map]
  apply union S (fun L => chart L A)
  · intro L m
    exact chartSolve L A ih (fun U sub a ha => (spec a).2 U
      (fun x hx => ((eq x).mp ⟨L,m,sub _ hx⟩).2 a ha))
  · intro x
    constructor
    · rintro ⟨h,t⟩
      obtain ⟨L,m,hx⟩ := (eq x).mpr ⟨h,fun a ha => (spec a).1 x (t a ha)⟩
      exact ⟨L,m,hx,t⟩
    · rintro ⟨L,m,h,t⟩
      exact ⟨((eq x).mp ⟨L,m,h⟩).1,t⟩

theorem solve (gates : Gates) (P : Presburger n) (A : List (Atom n)) :
    Solved (solution P A) := by
  generalize eq : A.map Atom.level = levels
  induction levels using descent.induction generalizing n with
  | h l ih =>
    apply step gates
    intro k Q B down
    rw [eq] at down
    exact ih _ down Q B rfl

end AckermannBVASS.Joint
