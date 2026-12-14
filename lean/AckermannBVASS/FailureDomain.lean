import AckermannBVASS.BoundedCoordinates
import AckermannBVASS.OrdinaryCover

namespace AckermannBVASS

def OrdinaryVASS.failureIdeals (V : OrdinaryVASS d) (b : Vec d) (p : Fin V.states) : List (Ideal d) :=
  complementIdeals (((V.saturateCover b []).filter (fun x => x.1 == p)).map Prod.snd)

theorem OrdinaryVASS.failureIdeals_correct (V : OrdinaryVASS d) (b x : Vec d) (p : Fin V.states) :
    (∃ I ∈ V.failureIdeals b p, I.holds x) ↔ ¬ CoverAt V.graph b p x := by
  rw [← V.saturateCover_correct b p x]
  unfold OrdinaryVASS.failureIdeals
  rw [complementIdeals_correct]
  constructor
  · intro h
    rintro ⟨⟨q,y⟩,mem,eq,dom⟩
    change q = p at eq
    subst q
    exact h y (List.mem_map.mpr ⟨(p,y), List.mem_filter.mpr ⟨mem,by simp⟩,rfl⟩) dom
  · intro h y mem dom
    obtain ⟨⟨q,z⟩,hFilt,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hMem,hEq⟩ := List.mem_filter.mp hFilt
    exact h ⟨(q,z),hMem, beq_iff_eq.mp hEq,dom⟩

private theorem mem_le_max (xs : List Nat) {n : Nat} (h : n ∈ xs) :
    n ≤ xs.foldr max 0 := by
  induction xs with
  | nil => cases h
  | cons a as ih =>
    change n ≤ max a (as.foldr max 0)
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih rest) (Nat.le_max_right ..)

def OrdinaryVASS.failureBound (V : OrdinaryVASS d) (b : Vec d) : Nat :=
  ((List.finRange V.states).flatMap (fun p =>
    (V.failureIdeals b p).flatMap (fun I =>
      (List.finRange d).map (fun j => (I j).getD 0)))).foldr max 0

theorem OrdinaryVASS.failureBound_ge (V : OrdinaryVASS d) (b : Vec d)
    (p : Fin V.states) {I : Ideal d} (mem : I ∈ V.failureIdeals b p)
    {j : Fin d} {n : Nat} (bound : I j = some n) : n ≤ V.failureBound b := by
  apply mem_le_max
  apply List.mem_flatMap.mpr
  refine ⟨p,List.mem_finRange _, List.mem_flatMap.mpr ⟨I,mem,?_⟩⟩
  exact List.mem_map.mpr ⟨j,List.mem_finRange _,by simp [bound]⟩

def OrdinaryVASS.failureDomain (V : OrdinaryVASS d) (b : Vec d) : ClosedIdealDomain V.edge where
  atState := V.failureIdeals b
  bound := V.failureBound b
  bounded p I hi j n he := V.failureBound_ge b p hi he
  closed p q I hi a he x y hx app := by
    apply (V.failureIdeals_correct b y q).mpr
    have failure := (V.failureIdeals_correct b x p).mp ⟨I,hi,hx⟩
    have one : step V.graph p q x y := OrdinaryVASS.step_iff.mpr ⟨a,he,fun j => by
      have e := congrFun app j
      simp only [intVec,addEffect] at e
      simp [zero,sumList]
      omega⟩
    exact cover_backward_closed one failure

theorem OrdinaryVASS.failureDomain_notTop (V : OrdinaryVASS d) (b : Vec d)
    (p : Fin V.states) (I : Ideal d) (hi : I ∈ (V.failureDomain b).atState p) :
    ∃ j n, I j = some n := by
  classical
  by_cases finite : ∃ j n, I j = some n
  · exact finite
  · have covers : I.holds b := fun j n h => False.elim (finite ⟨j,n,h⟩)
    have fail := (V.failureIdeals_correct b b p).mp ⟨I,hi,covers⟩
    exact False.elim (fail ⟨p,b,.nil,fun j => Nat.le_refl _⟩)

theorem OrdinaryVASS.failure_walk_bounded (V : OrdinaryVASS d) {b x y : Vec d}
    {p q : Fin V.states} {w : List (Effect d)}
    (walk : EffectWalk V.edge p q w) (run : Trace (intVec x) w (intVec y))
    (failure : ¬ CoverAt V.graph b p x) :
    ∃ j, boundedCounter j (V.failureBound b) x w :=
  (V.failureDomain b).walk_bounded (V.failureDomain_notTop b) walk run
    ((V.failureIdeals_correct b x p).mpr failure)

end AckermannBVASS
