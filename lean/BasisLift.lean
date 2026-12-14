import SiblingBox

namespace AckermannBVASS.Siblings
open Rows Trees

variable (sel : Fin n → Fin d) (sub : Fin k → Fin n) (T : Table D d q)
    (M : List (Mark q n))

def coversOn := ∀ p x, Reach (system T) p x →
  ∃ y, (p,y) ∈ M ∧ ∀ i, y (sub i) ≤ x (sel (sub i))

variable {sel sub T M} {b : Vec n}

theorem preimage {V : OrdinaryVASS n} {p r : Fin V.states} {x : Vec k}
    (hit : ∃ y, CoverAt V.graph b p y ∧ dominates z (project sub y))
    (e : (⟨r,p,a⟩ : Edge (Fin V.states) n) ∈ V.edges)
    (ge : ∀ i, (z i : Int) ≤ (x i : Int) + a (sub i)) :
    ∃ y, CoverAt V.graph b r y ∧ dominates x (project sub y) := by
  obtain ⟨y,hy,le⟩ := hit
  let t : Vec n := fun j => ((y j : Int) - a j).toNat
  refine ⟨t,extend_path hy e (fun j => by unfold t; omega),fun i => ?_⟩
  have h : y (sub i) ≤ z i := le i
  have := ge i
  simp only [project,t]
  omega

theorem lift_success (solve : Unary.Solver D d) (all : coversOn sel sub T M)
    (h : Actual (fun i => sel (sub i)) T (project sub b) p z) :
    ∃ y, CoverAt (graph solve sel T M).graph b p y ∧ dominates z (project sub y) := by
  induction h with
  | hit dom => exact ⟨b,⟨_,_,.nil,fun _ => Nat.le_refl _⟩,dom⟩
  | single e eq _ ih =>
    obtain ⟨a,mem,ge⟩ := dominated solve sel (zero n) ((singles_spec ..).mpr e)
    refine preimage (V := graph solve sel T M) (a := a) ih (List.mem_append_left _ mem) ?_
    intro i
    have := eq i
    have h := ge (sub i)
    simp only [zero] at h
    omega
  | pair e side eq _ ih =>
    obtain ⟨v,mem,dom⟩ := all _ _ side
    obtain ⟨a,edge,ge⟩ := dominated solve sel v ((twins_spec ..).mpr e)
    refine preimage (V := graph solve sel T M) (a := a) ih
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(_,v),mem,edge⟩)) ?_
    intro i
    have := eq i
    have := ge (sub i)
    have := dom i
    omega

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
  (b : Vec n) (M : List (Mark q n))

def basis : List (Mark q n) := UnaryPrune.early (graph solve sel T M) b
def boxBase := ((M ++ basis solve sel T b M).map (fun t => norm t.2)).sum

theorem entry (u : Mark q n) (h : u ∈ M ++ basis solve sel T b M) (j : Fin n) :
    u.2 j ≤ boxBase solve sel T b M :=
  Nat.le_trans (norm_covers _ _) (summand (List.mem_map.mpr ⟨u,h,rfl⟩))

variable {sel T b M}

theorem lifted (all : coversOn sel sub T M)
    (hit : Actual (fun i => sel (sub i)) T (project sub b) p (project sub x))
    (high : ∀ j, (¬ ∃ i, sub i = j) → boxBase solve sel T b M ≤ x j) :
    success solve sel T M b p x = true := by
  obtain ⟨y,hy,le⟩ := lift_success solve all hit
  obtain ⟨t,mem,eq,dom⟩ := (basisCoversB_correct ..).mp ((success_spec ..).mpr hy)
  apply (basisCoversB_correct ..).mpr
  refine ⟨t,mem,eq,fun j => ?_⟩
  by_cases h : ∃ i, sub i = j
  · obtain ⟨i,rfl⟩ := h
    exact Nat.le_trans (dom _) (le i)
  · exact Nat.le_trans (entry solve sel T b M t (List.mem_append_right _ mem) j) (high j h)

end AckermannBVASS.Siblings
