import PathBridge

namespace AckermannBVASS.Joint
open Eliminate

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

def mid (L : LinearChart n) (N : Nat) := add (L.advance N).1 (periodSum L.2)

theorem midpoint (L : LinearChart n) (N : Nat) : mid L N = (L.advance (N+1)).1 := by
  funext j
  simp [mid,LinearChart.advance,add,nsmul,Nat.add_mul,Nat.add_assoc]

theorem deepPoint (hx : (L.advance (N+2)).holds x) :
    ∃ c : Vec L.2.length, x = add (add (mid L N) (periodSum L.2)) (monoidSum L.2 c) := by
  obtain ⟨c,rfl⟩ := hx
  refine ⟨c,?_⟩
  rw [midpoint,show add (L.advance (N+1)).1 (periodSum L.2) = (L.advance (N+2)).1
    from midpoint L (N+1)]
  rfl

theorem aboveMid (hx : (L.advance (N+2)).holds x) : dominates x (mid L N) := by
  obtain ⟨c,rfl⟩ := deepPoint hx
  intro j
  simp only [add]
  omega

theorem deepGrade (good : Open V p q i j L ret) (hx : (L.advance (N+2)).holds x)
    (sep : Separator id V.generators h) :
    grade h (delta i j (mid L N)) < grade h (delta i j x) := by
  obtain ⟨c,rfl⟩ := deepPoint hx
  rw [grade_eq,grade_eq,add_delta,add_delta,Restrict.eval_add,Restrict.eval_add]
  have := good.strict.2 h sep
  have := drift good.ins sep c
  omega

def surplus (i j : Fin d → Fin n) (b : Vec n) (w : List (Effect d)) :=
  pathReserve (project i b) (project j b) w

theorem surplus_eq (i j : Fin d → Fin n) (b : Vec n) (w : List (Effect d)) :
    addEffect (surplus i j b w) (delta i j b) = wordEffect w := by
  funext t
  simp only [addEffect,surplus,pathReserve,project,delta]
  omega

theorem reserveStrict (good : Open V p q i j L ret) (hw : EffectWalk V.edge p q w)
    (large : ∀ g ∈ DualBasis.rows V.generators,
      grade g.val (delta i j (mid L N)) < grade g.val (wordEffect w)) :
    Strict V.generators (surplus i j (mid L N) w) := by
  apply DualBasis.sufficient
  · have start : L.holds (mid L N) := by rw [midpoint]; exact Dimension.atStep L _
    obtain ⟨u,_,e⟩ := good.ins _ start
    have lat := V.closed_span _ _ (hw.append good.back)
    rw [wordEffect_append] at lat
    have eq : surplus i j (mid L N) w =
        addEffect (addEffect (wordEffect w) (wordEffect ret))
          (negEffect (weightedEffect V.generators u)) := by
      rw [e]
      funext l
      have := congrFun (surplus_eq i j (mid L N) w) l
      simp only [addEffect,negEffect] at this ⊢
      omega
    rw [eq]
    exact lat.add (IntegerEffectSpan.neg ⟨u,rfl⟩)
  intro g hg
  have e := large g hg
  rw [← surplus_eq i j (mid L N) w,grade_add,grade_eq] at e
  rw [grade_eq] at e
  omega

end AckermannBVASS.Joint
