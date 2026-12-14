import RayStart

namespace AckermannBVASS.Dimension
open Charts Siblings Rank Rows Eliminate

variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (solve : Unary.Solver D d) (p : Fin q)

structure Ray where
  base : Vec d
  step : Vec d
  strict : Strict H (intVec step)
  run : Reach (Rows.system T) p base
  hit : Actual id T (need C solve) p base

def Ray.contains (R : Ray C solve p) (x : Vec d) :=
  dominates x (add R.base R.step) ∧
    ∀ g ∈ DualBasis.rows H, dot g.val (intVec (add R.base R.step)) < dot g.val (intVec x)

abbrev Part := Face H ⊕ Ray C solve p

def Part.contains (z : Part C solve p) (x : Vec d) :=
  match z with
  | .inl f => f.low x
  | .inr R => R.contains C solve p x

variable {C solve p}

def covers (L : List (Part C solve p)) (x : Vec d) :=
  ∃ z ∈ L, Part.contains C solve p z x

def Fits (C : Core T r H) (solve : Unary.Solver D d) (p : Fin q) (L : LinearChart d) :=
  ∀ x, L.holds x → Good C solve p x

variable {L : LinearChart d}

theorem atStep (L : LinearChart d) (n : Nat) :
    L.holds (add L.1 (nsmul n (periodSum L.2))) := by
  exact ⟨fun i => n * 1,by rw [monoidSum_mul]; rfl⟩

theorem basePoint (L : LinearChart d) : L.holds L.1 :=
  ⟨fun _ => 0,by rw [monoidSum_zero]; funext j; simp [add,zero]⟩

theorem strictStep (ok : Fits C solve p L)
    (pos : ∀ g ∈ DualBasis.rows H, 0 < dot g.val (intVec (periodSum L.2))) :
    Strict H (intVec (periodSum L.2)) :=
  DualBasis.sufficient H (latDiff (ok _ (basePoint L)).1
    (ok _ ⟨fun _ => 1,rfl⟩).1) pos

def rayAt (ok : Fits C solve p L) (hs : Strict H (intVec (periodSum L.2))) (n : Nat)
    (run : Reach (Rows.system T) p (add L.1 (nsmul n (periodSum L.2)))) : Ray C solve p :=
  ⟨_,_,hs,run,(ok _ (atStep L n)).2.1⟩

theorem insideRay (ok : Fits C solve p L) (hs : Strict H (intVec (periodSum L.2))) (n : Nat)
    (run : Reach (Rows.system T) p (add L.1 (nsmul n (periodSum L.2))))
    (hx : (L.advance (n+2)).holds x) : (rayAt ok hs n run).contains C solve p x := by
  obtain ⟨c,rfl⟩ := hx
  change dominates (add (add L.1 (nsmul (n+2) (periodSum L.2))) (monoidSum L.2 c))
    (add (add L.1 (nsmul n (periodSum L.2))) (periodSum L.2)) ∧ _
  constructor
  · intro j
    simp only [add,nsmul,Nat.add_mul]
    omega
  · intro g hg
    have le := drift (g := g.val) (P := L.2) (a := L.1)
      (fun x h => (ok x h).2.2 g hg) c
    have := hs.2 g.val g.property
    simp only [rayAt,LinearChart.advance,add_eval,mul_eval,Int.natCast_add,Int.add_mul]
    omega

def choosePart (ok : Fits C solve p L) :
    (Σ f : Part C solve p, {n : Nat // ∀ x, L.holds x →
      Part.contains C solve p f x ∨ ∃ U ∈ LinearChart.shallow n L.1 L.2, U.holds x}) := by
  let test := fun g : {g // Separator id H g} => decide (dot g.val (intVec (periodSum L.2)) ≤ 0)
  match e : ((DualBasis.rows H).filter test).head? with
  | some g =>
    obtain ⟨mem,hg⟩ := List.mem_filter.mp (List.mem_of_mem_head? e)
    let f : Face H := ⟨g.val,(dot g.val (intVec L.1)).natAbs,g.property⟩
    refine ⟨.inl f,0,fun x hx => .inl ?_⟩
    change dot g.val (intVec x) ≤ ((dot g.val (intVec L.1)).natAbs : Int)
    have low : dot g.val (intVec (periodSum L.2)) ≤ 0 := of_decide_eq_true hg
    rw [constant (g := g.val) (fun y h => (ok y h).2.2 g mem) (by omega) hx]
    omega
  | none =>
    have hs := strictStep ok (by
      intro g mem
      apply Int.lt_of_not_ge
      intro le
      have h : g ∈ (DualBasis.rows H).filter test := List.mem_filter.mpr ⟨mem,decide_eq_true le⟩
      rw [List.head?_eq_none_iff.mp e] at h
      contradiction)
    let n := start solve (eventual C solve (ok _ (basePoint L)) hs)
    refine ⟨.inr (rayAt ok hs n.val n.property),n.val+2,?_⟩
    intro x hx
    exact (L.deep_or_shallow _ hx).imp_left (insideRay ok hs _ n.property)

end AckermannBVASS.Dimension
