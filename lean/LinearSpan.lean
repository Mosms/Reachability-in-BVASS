import LinearFiber
namespace AckermannBVASS.Small
open Relations
variable {H : Fin m → Effect d} {w : Effect d}

def oriented (H : Fin m → Effect d) (s : Fin d → Bool) :=
  fun i j => if s j then -H i j else H i j

theorem flip (s : Fin d → Bool) (v : Effect m) (j : Fin d) :
    weightedEffect (oriented H s) v j =
      if s j then -weightedEffect H v j else weightedEffect H v j := by
  cases e : s j
  · simp [weightedEffect,oriented,e]
  · have g := congrFun (weightedEffect_scale H v (-1)) j
    simp [weightedEffect] at g
    simpa [weightedEffect,oriented,e,Int.neg_mul,Int.mul_neg] using g

def spanSystem (H : Fin m → Effect d) := Cosets.equations id H (fun _ => 0)

theorem span_ok : (spanSystem H).homogeneous := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  simp [Cosets.row,AffineTerm.add,AffineTerm.scale,Invariant.coord]

theorem small_positive (x : Vec d) (h : IntegerEffectSpan H (intVec x)) :
    ∃ z, weightedEffect H z = intVec x ∧
      ∀ i, (z i).natAbs ≤ radius (spanSystem H)*total x := by
  have a : Cosets.member id H (fun _ => 0) x :=
    ⟨_,h,by funext j; simp [Tail.mask,addEffect]⟩
  obtain ⟨y,g,e⟩ := (Cosets.spec ..).mp a
  obtain ⟨t,b,c,l⟩ := homogeneous_fiber _ (span_ok (H := H)) (Fin.castAdd (m+m)) g
  rw [e] at c l
  obtain ⟨u,r,rfl⟩ := splitVec t
  obtain ⟨v,z,rfl⟩ := splitVec r
  have eq : u = x := by simpa [project,funext_iff] using c
  subst u
  refine ⟨fun i => (v i:Int)-z i,?_,?_⟩
  · funext j
    have q := b _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
    rw [Cosets.eval] at q
    simp [intVec] at q ⊢
    omega
  · intro i
    have r := l ((i.castAdd m).natAdd d)
    have t := l ((i.natAdd m).natAdd d)
    rw [pack_r,pack_l] at r
    rw [pack_r,pack_r] at t
    dsimp
    omega

def factor (H : Fin m → Effect d) :=
  ((boxVectors 1 d).map fun v => radius (spanSystem (oriented H (fun j => v j == 1)))).sum

theorem short_coeff (h : IntegerEffectSpan H w) :
    ∃ z, weightedEffect H z = w ∧ ∀ i, (z i).natAbs ≤ factor H * edgeMagnitude w := by
  let v : Vec d := fun j => if w j < 0 then 1 else 0
  let s := fun j => v j == 1
  let x : Vec d := fun j => (w j).natAbs
  have pos : IntegerEffectSpan (oriented H s) (intVec x) := by
    obtain ⟨z,hz⟩ := h
    refine ⟨z,?_⟩
    funext j
    rw [flip,hz]
    simp [s,x,v,intVec]
    split <;> omega
  obtain ⟨z,e,g⟩ := small_positive x pos
  refine ⟨z,?_,fun i => Nat.le_trans (g i) (Nat.mul_le_mul_right _ ?_)⟩
  · funext j
    have t := congrFun e j
    rw [flip] at t
    simp [s,x,v,intVec] at t
    split at t <;> omega
  · exact Siblings.summand (List.mem_map.mpr ⟨v,(boxVectors_correct ..).mpr
      (by intro j; unfold v; split <;> omega),rfl⟩)
end AckermannBVASS.Small
