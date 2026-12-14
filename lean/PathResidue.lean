import PathReserve

namespace AckermannBVASS.Joint
open Eliminate

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

def ceiling (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (L : LinearChart n) (N : Nat) : Nat :=
  let A := DualBasis.rows V.generators
  let row := fun t : Fin A.length => (A.get t).val
  let pot := fun t => V.potential (row t) p
  let θ := fun t => grade (row t) (delta i j (mid L N)) + pot t p - pot t q + 1
  let target := fun t => (θ t).toNat
  let C := (List.ofFn target).sum
  let K := (taggedControls C A.length V.states).length
  K

theorem residualBound (good : Open V p q i j L ret) (N : Nat) :
    let K := ceiling V p q i j L N
    ∀ x, (L.advance (N+2)).holds x →
    Path V.graph p (project i x) q (project j x) →
    ∃ w : List (Effect d), ∃ ports : List (Fin V.states), w.length ≤ K ∧ ports.length ≤ K ∧ EffectWalk V.edge p q w ∧
      Strict V.generators (surplus i j (mid L N) w) ∧
      ∃ b : BatchPath V.edge p q (project i (mid L N)) (project j (mid L N)) w ports,
        b.source = project i x ∧ b.target = project j x := by
  let A := DualBasis.rows V.generators
  let row := fun t : Fin A.length => (A.get t).val
  let pot := fun t => V.potential (row t) p
  let θ := fun t => grade (row t) (delta i j (mid L N)) + pot t p - pot t q + 1
  let target := fun t => (θ t).toNat
  let C := (List.ofFn target).sum
  let K := (taggedControls C A.length V.states).length
  dsimp only
  intro x deep run
  obtain ⟨u,path,tr⟩ := V.path_executes_iff.mp run
  have eq : wordEffect u = delta i j x := wordEffect_of_trace tr
  have positive (t : Fin A.length) (a b : Fin V.states) (e) (he : V.edge a b e) :
      0 ≤ grade (row t) e + pot t a - pot t b :=
    V.potential_edge _ p a b (closed (A.get t).property) (good.strong _ _) he
  have lim (t) : target t ≤ C := Siblings.summand (List.mem_ofFn.mpr ⟨t,rfl⟩)
  have ample (t) : (target t : Int) ≤ grade (row t) (wordEffect u) + pot t p - pot t q := by
    have pos : 0 ≤ grade (row t) (wordEffect u) + pot t p - pot t q := by
      have aux {a b w} (walk : EffectWalk V.edge a b w) :
          0 ≤ grade (row t) (wordEffect w) + pot t a - pot t b := by
        induction walk with
        | nil => simp [show wordEffect ([] : List (Effect d)) = fun _ => 0 by funext j; simp [wordEffect],grade_zero]
        | cons e _ ih =>
          have := positive t _ _ _ e
          rw [wordEffect_cons,grade_add]
          omega
      exact aux path
    have gt := deepGrade good deep (A.get t).property
    rw [← eq] at gt
    change grade (row t) _ < grade (row t) _ at gt
    unfold target θ
    omega
  obtain ⟨w,ports,gaps,tags,dec,len,big⟩ :=
    tagged_short_residual path row pot C positive target lim ample
  have proj := GapPath.map_controls (F := V.edge) Prod.fst (fun _ _ _ h => h.1) dec
  have walk : EffectWalk V.edge p q w := proj.residual
  have le : w.length+1 ≤ K := len
  refine ⟨w,ports.map Prod.fst,by change w.length ≤ K; omega,by rw [List.length_map,dec.residual_length]; exact le,
    walk,reserveStrict good walk ?_,
    ⟨_,_,u,gaps,proj,tr,project_dominates _ (aboveMid deep),project_dominates _ (aboveMid deep)⟩,
    rfl,rfl⟩
  intro g mem
  obtain ⟨t,rfl⟩ := List.mem_iff_get.mp mem
  have h := big t
  change grade (row t) _ < grade (row t) _
  unfold target θ at h
  omega

theorem residual (good : Open V p q i j L ret) (N : Nat) :
    ∃ K : Nat, ∀ x, (L.advance (N+2)).holds x →
    Path V.graph p (project i x) q (project j x) →
    ∃ w : List (Effect d), ∃ ports : List (Fin V.states), w.length ≤ K ∧ ports.length ≤ K ∧ EffectWalk V.edge p q w ∧
      Strict V.generators (surplus i j (mid L N) w) ∧
      ∃ b : BatchPath V.edge p q (project i (mid L N)) (project j (mid L N)) w ports,
        b.source = project i x ∧ b.target = project j x := by
  exact ⟨_,residualBound good N⟩

end AckermannBVASS.Joint
