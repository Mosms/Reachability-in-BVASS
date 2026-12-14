import PathCover
namespace AckermannBVASS.UnaryPrune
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


variable (V : OrdinaryVASS d) (b : Vec d)

def Complete (A : List (Mark V.states d)) (k : Nat) :=
  ∀ p q w, EffectWalk V.edge p q w → w.length < k → (p,need b w) ∈ A

theorem advance {A : List (Mark V.states d)} (h : Complete V b A k) :
    Complete V b (V.candidates b A) (k+1) := by
  intro p q w walk le
  cases walk with
  | nil => exact candidate_seed V b A _
  | cons edge tail =>
    simp only [List.length_cons,Nat.succ_lt_succ_iff] at le
    exact candidate_predecessor V b A ⟨_,_,_⟩ edge _ (h _ _ _ tail le)

def rounds (A : List (Mark V.states d)) : Nat → List (Mark V.states d)
  | 0 => A
  | k+1 =>
    let C := V.candidates b A
    if C.all (basisCoversB A) then A else rounds C k

theorem rounds_spec (k : Nat) (A : List (Mark V.states d)) (i : Nat)
    (h : Complete V b A i) (sound : ∀ z ∈ A, CoverAt V.graph b z.1 z.2)
    (len : bound V b < i+k) (p : Fin V.states) (x : Vec d) :
    BasisCovers (rounds V b A k) (p,x) ↔ CoverAt V.graph b p x := by
  have ok : BasisCovers A (p,x) → CoverAt V.graph b p x := by
    rintro ⟨⟨u,y⟩,m,e,g⟩
    change u = p at e
    subst u
    exact (sound _ m).upward g
  induction k generalizing A i with
  | zero =>
    refine ⟨ok,fun t => ?_⟩
    obtain ⟨q,y,w,l,e,f,dom⟩ := short V b t
    exact ⟨_,h _ _ _ e (by omega),rfl,(need_spec ..).mpr ⟨y,f,dom⟩⟩
  | succ k ih =>
    rw [rounds]
    split
    · rename_i stop
      refine ⟨ok,?_⟩
      rintro ⟨q,y,path,g⟩
      exact basis_of_run V b A (fun z m =>
        (basisCoversB_correct ..).mp (List.all_eq_true.mp stop z m)) path g
    · have next : ∀ z ∈ V.candidates b A, CoverAt V.graph b z.1 z.2 :=
        fun _ m => candidate_sound V b sound m
      apply ih _ (i+1) (advance V b h) next (by omega)
      rintro ⟨⟨u,y⟩,m,e,g⟩
      change u = p at e
      subst u
      exact (next _ m).upward g

def early := rounds V b [] (bound V b+1)

theorem early_spec (p : Fin V.states) (x : Vec d) :
    BasisCovers (early V b) (p,x) ↔ CoverAt V.graph b p x :=
  rounds_spec V b _ [] 0 (by simp [Complete]) (by simp) (by omega) p x
end AckermannBVASS.UnaryPrune
