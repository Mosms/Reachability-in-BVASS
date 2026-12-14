import EffectiveFailure

namespace AckermannBVASS.Joint.Effective
open Eliminate
variable {V : OrdinaryVASS d} {p q : Fin V.states}
  {i j : Fin d → Fin n} {L : LinearChart n} {g : Effect d}

def encode (S : Nat) (z : Int) (lo : -(S : Int) ≤ z) (hi : z ≤ (S : Int)) :
    {t : Fin (2*S+1) // tagGrade S t = z} := by
  let u := (z+(S : Int)).toNat
  have fine : u < 2*S+1 := by dsimp [u]; omega
  refine ⟨⟨u,fine⟩,?_⟩
  simp only [tagGrade,u]
  omega

def gradeCase (ok : Rank V r) (conn : Strong V) (sep : Separator id V.generators h)
    (eq : ∀ x, L.holds x → dot h (delta i j x) = θ) :
    Reduction (atom V ok p q i j) L.holds := by
  let low := fun t => (route V t p conn).val
  let high := fun t => (route V q t conn).val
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
  obtain ⟨a,ha⟩ := encode S 0 (by omega) (by omega)
  obtain ⟨z,hz⟩ := encode S θ (by unfold S; omega) (by unfold S; omega)
  have pos := (drop ok sep S).1
  have rank := (drop ok sep S).2
  let t := atom _ rank (packState (p,a)) (packState (q,z)) i j
  obtain ⟨K,spec⟩ := simple (a := atom V ok p q i j) t
    (.left _ _ (show r-1 < r by omega))
  refine ⟨K,fun x hx => ?_⟩
  rw [← spec,holds]
  exact V.grade_slice_reduce h S p q _ _ θ ((grade_eq h _).trans (eq x hx))
    (closed sep) low high (fun t => (route V t p conn).property.2)
    (fun t => (route V q t conn).property.2) l u a z ha hz

def classify (ok : Rank V r) (conn : Strong V) (ins : Inside V.generators i j g L) :
    Reduction (atom V ok p q i j) L.holds ⊕
      PLift (Strict V.generators (delta i j (periodSum L.2))) := by
  let a := delta i j (periodSum L.2)
  let R := DualBasis.rows V.generators
  let test := fun h : {h // Separator id V.generators h} => decide (dot h.val a ≤ 0)
  match e : (R.filter test).head? with
  | some h =>
    have le : dot h.val a ≤ 0 := of_decide_eq_true
      (List.mem_filter.mp (List.mem_of_mem_head? e)).2
    exact .inl (gradeCase ok conn h.property (fun x hx => flat ins h.property (Int.not_lt.mpr le) hx))
  | none =>
    refine .inr ⟨DualBasis.sufficient _ (lattice ins (fun _ => 1)) ?_⟩
    intro h mem
    apply Int.lt_of_not_ge
    intro l
    have m : h ∈ R.filter test := List.mem_filter.mpr ⟨mem,decide_eq_true l⟩
    rw [List.head?_eq_none_iff.mp e] at m
    contradiction
end AckermannBVASS.Joint.Effective
