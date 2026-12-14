import AckermannBVASS.FreshBasis
import AckermannBVASS.UnaryReduction
import AckermannBVASS.Coverability

namespace AckermannBVASS

def OrdinaryVASS.coverSeeds (V : OrdinaryVASS d) (b : Vec d) : List (Mark V.states d) :=
  (List.finRange V.states).map fun p => (p,b)

def OrdinaryVASS.predecessorMarks (V : OrdinaryVASS d) (basis : List (Mark V.states d)) :
    List (Mark V.states d) :=
  V.edges.flatMap fun edge =>
    (basis.filter (fun x => x.1 == edge.target)).map (fun x => (edge.source,updateDemand x.2 edge.update))

def OrdinaryVASS.candidates (V : OrdinaryVASS d) (b : Vec d) (basis : List (Mark V.states d)) :
    List (Mark V.states d) :=
  V.coverSeeds b ++ V.predecessorMarks basis

private theorem candidate_sound (V : OrdinaryVASS d) (b : Vec d) {basis : List (Mark V.states d)}
    (sound : ∀ x ∈ basis, CoverAt V.graph b x.1 x.2)
    {y : Mark V.states d} (hy : y ∈ V.candidates b basis) :
    CoverAt V.graph b y.1 y.2 := by
  rcases List.mem_append.mp hy with seed | pred
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp seed
    exact ⟨p,b,.nil,fun _ => Nat.le_refl _⟩
  · obtain ⟨e,edge,post⟩ := List.mem_flatMap.mp pred
    obtain ⟨x,mem,rfl⟩ := List.mem_map.mp post
    obtain ⟨hx,eq⟩ := List.mem_filter.mp mem
    have state : x.1 = e.target := beq_iff_eq.mp eq
    have hit := sound x hx
    rw [state] at hit
    have pred := ordinary_predecessor (a := e.update) (x := updateDemand x.2 e.update) (b := x.2)
    obtain ⟨v,eq,dom⟩ := pred.mpr (fun _ => Nat.le_refl _)
    have step' : step V.graph e.source e.target (updateDemand x.2 e.update) v :=
      OrdinaryVASS.step_iff.mpr ⟨e.update,by cases e; exact edge,fun j => by
        have hj := eq j
        simp [zero,sumList]
        omega⟩
    exact (hit.upward dom).step step'

private theorem candidate_seed (V : OrdinaryVASS d) (b : Vec d) (basis : List (Mark V.states d))
    (p : Fin V.states) : (p,b) ∈ V.candidates b basis :=
  List.mem_append_left _ (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩)

private theorem candidate_predecessor (V : OrdinaryVASS d) (b : Vec d)
    (basis : List (Mark V.states d)) (e : Edge (Fin V.states) d)
    (he : e ∈ V.edges) (v : Vec d) (hv : (e.target,v) ∈ basis) :
    (e.source,updateDemand v e.update) ∈ V.candidates b basis := by
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨(e.target,v),List.mem_filter.mpr ⟨hv,by simp⟩,rfl⟩⟩

local instance (q d : Nat) : WellFoundedRelation (List (Mark q d)) :=
  ⟨FreshInsert,fresh_wellFounded q d⟩

private theorem fresh_of_find {basis choices : List (Mark q d)} {x : Mark q d}
    (found : choices.find? (fun y => !(basisCoversB basis y)) = some x) :
    FreshInsert (x::basis) basis := by
  refine ⟨x,rfl,fun h => ?_⟩
  have new := List.find?_some found
  rw [(basisCoversB_correct _ _).mpr h] at new
  contradiction

/-- Backward coverability saturation. Its recursive calls insert a new demand
    which is outside the upward closure of the current basis. -/
def OrdinaryVASS.saturateCover (V : OrdinaryVASS d) (b : Vec d) (basis : List (Mark V.states d)) :
    List (Mark V.states d) :=
  match _found : (V.candidates b basis).find? (fun y => !(basisCoversB basis y)) with
  | none => basis
  | some x => V.saturateCover b (x::basis)
termination_by basis
decreasing_by exact fresh_of_find (by assumption)

theorem OrdinaryVASS.saturateCover_properties (V : OrdinaryVASS d) (b : Vec d)
    (basis : List (Mark V.states d)) (sound : ∀ x ∈ basis, CoverAt V.graph b x.1 x.2) :
    let A := V.saturateCover b basis
    (∀ x ∈ A, CoverAt V.graph b x.1 x.2) ∧
      (∀ x ∈ V.candidates b A, BasisCovers A x) := by
  rw [OrdinaryVASS.saturateCover]
  split
  · rename_i hnone
    refine ⟨sound,fun x hx => (basisCoversB_correct _ _).mp ?_⟩
    have keep := List.find?_eq_none.mp hnone x hx
    cases hc : basisCoversB basis x with
    | false => simp [hc] at keep
    | true => rfl
  · rename_i x found
    have inC := List.mem_of_find?_eq_some found
    have good := candidate_sound V b sound inC
    exact V.saturateCover_properties b (x::basis) (fun y hy => by
      rcases List.mem_cons.mp hy with rfl | hy
      · exact good
      · exact sound y hy)
termination_by basis
decreasing_by exact fresh_of_find (by assumption)

private theorem basis_of_run (V : OrdinaryVASS d) (b : Vec d) (basis : List (Mark V.states d))
    (stable : ∀ x ∈ V.candidates b basis, BasisCovers basis x)
    {p q : Fin V.states} {x y : Vec d} (run : Path V.graph p x q y)
    (covers : dominates y b) : BasisCovers basis (p,x) := by
  induction run with
  | nil =>
    exact (stable _ (candidate_seed V b basis _)).grow ⟨rfl,covers⟩
  | @cons p r x z q y stepHere _ ih =>
    obtain ⟨⟨r',v⟩,hv,eq,hz⟩ := ih covers
    change r' = r at eq
    subst r'
    obtain ⟨a,edge,ef⟩ := OrdinaryVASS.step_iff.mp stepHere
    have demand := (ordinary_predecessor (a := a) (x := x) (b := v)).mp
      ⟨z,fun j => by
        have hj := ef j
        simp [sumList,zero] at hj
        omega,hz⟩
    have insert := candidate_predecessor V b basis (⟨p,r,a⟩ : Edge (Fin V.states) d) edge v hv
    exact (stable _ insert).grow ⟨rfl,demand⟩

/-- Exact computation of the upward coverability domain of a finite ordinary VASS. -/
theorem OrdinaryVASS.saturateCover_correct (V : OrdinaryVASS d) (b : Vec d)
    (p : Fin V.states) (x : Vec d) :
    BasisCovers (V.saturateCover b []) (p,x) ↔ CoverAt V.graph b p x := by
  obtain ⟨sound,stable⟩ := V.saturateCover_properties b [] (by simp)
  constructor
  · rintro ⟨⟨q,y⟩,mem,eq,dom⟩
    change q = p at eq
    subst q
    exact (sound _ mem).upward dom
  · rintro ⟨q,y,path,cover⟩
    exact basis_of_run V b _ stable path cover

end AckermannBVASS
