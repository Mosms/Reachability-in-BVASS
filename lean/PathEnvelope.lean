import PathAccess

namespace AckermannBVASS.Joint
open Inventory Invariant Eliminate

variable (H : Fin m → Effect d) (i j : Fin d → Fin n) (g : Effect d)

def delta (x : Vec n) : Effect d := fun t => (x (j t) : Int) - x (i t)

def envelope : Presburger n :=
  Presburger.bind n m (zeros fun t =>
    let a : AffineTerm (n+m) := ⟨renameRow _ (fun l => H l t) (leftVars n),-g t⟩
    (a.add (coord (rightVars m (i t)))).add ((coord (rightVars m (j t))).scale (-1)))

theorem envelope_spec (x : Vec n) :
    (envelope H i j g).holds x ↔ Hull H (addEffect (delta i j x) g) := by
  rw [envelope,Presburger.bind_correct]
  have eq (z : Vec m) (t : Fin d) :
      affine (renameRow _ (fun l => H l t) (leftVars n)) (-g t) (prependValues n z x) =
        -g t + weightedEffect H (intVec z) t := by
    rw [affine_rename]
    simp [affine,weightedEffect,intVec,prependValues_left,Int.mul_comm]
  simp only [zeros_iff,AffineTerm.value_add,AffineTerm.value_scale,coord_eval,prependValues_right]
  simp only [AffineTerm.value,eq]
  constructor
  · rintro ⟨z,h⟩
    refine ⟨intVec z,fun _ => Int.natCast_nonneg _,funext fun t => ?_⟩
    have := h t
    simp only [addEffect,delta]
    omega
  · rintro ⟨v,pos,e⟩
    let z := fun t => (v t).toNat
    have same : intVec z = v := funext fun t => Int.toNat_of_nonneg (pos t)
    refine ⟨z,fun t => ?_⟩
    rw [same,e]
    simp only [addEffect,delta]
    omega

theorem necessary {V : OrdinaryVASS d} {p q : Fin V.states} (back : EffectWalk V.edge q p ret)
    (h : Path V.graph p (project i x) q (project j x)) :
    (envelope V.generators i j (wordEffect ret)).holds x := by
  obtain ⟨w,path,tr⟩ := V.path_executes_iff.mp h
  have gen := cycles V (path.append back)
  rw [wordEffect_append,wordEffect_of_trace tr] at gen
  exact (envelope_spec ..).mpr gen

theorem closed {V : OrdinaryVASS d} (sep : Separator id V.generators h) (p w)
    (path : EffectWalk V.edge p p w) : 0 ≤ grade h (wordEffect w) := by
  obtain ⟨v,pos,e⟩ := cycles V path
  rw [grade_eq,← e]
  exact sep.cone _ pos

theorem add_delta (x y : Vec n) :
    delta i j (add x y) = addEffect (delta i j x) (delta i j y) := by
  funext t
  simp only [delta,addEffect,add,Int.natCast_add]
  omega

theorem mul_delta (k : Nat) (x : Vec n) :
    delta i j (nsmul k x) = scaleEffect k (delta i j x) := by
  funext t
  simp [delta,nsmul,scaleEffect,Int.mul_sub]

variable {H i j g} {L : LinearChart n}
def Inside (H : Fin m → Effect d) (i j : Fin d → Fin n) (g : Effect d) (L : LinearChart n) :=
  ∀ x, L.holds x → Hull H (addEffect (delta i j x) g)

theorem lattice (ins : Inside H i j g L) (c : Vec L.2.length) :
    IntegerEffectSpan H (delta i j (monoidSum L.2 c)) := by
  obtain ⟨a,_,e⟩ := ins _ (Dimension.basePoint L)
  obtain ⟨b,_,f⟩ := ins _ ⟨c,rfl⟩
  have eq : delta i j (monoidSum L.2 c) = addEffect (weightedEffect H b)
      (negEffect (weightedEffect H a)) := by
    rw [e,f,add_delta]
    funext t
    simp only [addEffect,negEffect]
    omega
  rw [eq]
  exact (show IntegerEffectSpan H _ from ⟨b,rfl⟩).add (IntegerEffectSpan.neg ⟨a,rfl⟩)

end AckermannBVASS.Joint
