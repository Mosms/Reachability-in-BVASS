import PathDrift

namespace AckermannBVASS.Joint
open Eliminate
variable {V : OrdinaryVASS d} {p q : Fin V.states}
  {i j : Fin d → Fin n} {L : LinearChart n} {g : Effect d}

theorem gradeCase (ok : Rank V r) (conn : Strong V) (sep : Separator id V.generators h)
    (eq : ∀ x, L.holds x → dot h (delta i j x) = θ) :
    Reduce (atom V ok p q i j) L.holds := by
  let low := fun t => Classical.choose (conn t p)
  let high := fun t => Classical.choose (conn q t)
  let f := fun t => (grade h (wordEffect (low t))).natAbs
  let b := fun t => (θ + grade h (wordEffect (high t))).natAbs
  let S := θ.natAbs + (List.ofFn f).sum + (List.ofFn b).sum
  have l (t) : grade h (wordEffect (low t)) ≤ (S : Int) := by
    have this : f t ≤ (List.ofFn f).sum := Siblings.summand (List.mem_ofFn.mpr ⟨t,rfl⟩)
    unfold f at this
    unfold S f b
    omega
  have u (t) : θ + grade h (wordEffect (high t)) ≤ (S : Int) := by
    have this : b t ≤ (List.ofFn b).sum := Siblings.summand (List.mem_ofFn.mpr ⟨t,rfl⟩)
    unfold b at this
    unfold S f b
    omega
  obtain ⟨a,ha⟩ := grade_encode S 0 (by omega) (by omega)
  obtain ⟨z,hz⟩ := grade_encode S θ (by unfold S; omega) (by unfold S; omega)
  obtain ⟨pos,rank⟩ := drop ok sep S
  let t := atom _ rank (packState (p,a)) (packState (q,z)) i j
  obtain ⟨K,spec⟩ := simple (a := atom V ok p q i j) t
    (.left _ _ (show r-1 < r by omega))
  refine ⟨K,fun x hx => ?_⟩
  rw [← spec,holds]
  exact V.grade_slice_reduce h S p q _ _ θ ((grade_eq h _).trans (eq x hx))
    (closed sep) low high (fun t => Classical.choose_spec (conn t p))
    (fun t => Classical.choose_spec (conn q t)) l u a z ha hz

theorem classify (ok : Rank V r) (conn : Strong V) (ins : Inside V.generators i j g L) :
    Reduce (atom V ok p q i j) L.holds ∨ Strict V.generators (delta i j (periodSum L.2)) := by
  by_cases h : ∀ a, Separator id V.generators a → 0 < dot a (delta i j (periodSum L.2))
  · exact .inr ⟨lattice ins (fun _ => 1),h⟩
  obtain ⟨a,no⟩ := Classical.not_forall.mp h
  obtain ⟨sep,low⟩ := Classical.not_imp.mp no
  exact .inl (gradeCase ok conn sep (fun x hx => flat ins sep low hx))

end AckermannBVASS.Joint
