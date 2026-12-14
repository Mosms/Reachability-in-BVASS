import BoxSolve
import DNF
import AckermannBVASS.ColourOperations
import Cover

namespace AckermannBVASS.Slack
open Relations Invariant

def constraint (k : LinearKind) (a u v : AffineTerm n) :=
  match k with
  | .weak => a.add u
  | .equal => a
  | .congruence m => (a.add (u.scale (-(m : Int)))).add (v.scale (m : Int))

theorem constraint_spec (k : LinearKind) (t : Int) :
    k.holds t ↔ ∃ u v : Nat, (match k with
      | .weak => t + u
      | .equal => t
      | .congruence m => t + -(m : Int)*u + (m : Int)*v) = (0 : Int) := by
  cases k with
  | weak =>
    constructor
    · intro h
      change t ≤ 0 at h
      exact ⟨(-t).toNat,0,by simp; omega⟩
    · rintro ⟨u,v,h⟩
      change t + u = 0 at h
      change t ≤ 0
      omega
  | equal => simp [LinearKind.holds]
  | congruence m =>
    constructor
    · rintro ⟨a,rfl⟩
      refine ⟨a.toNat,(-a).toNat,?_⟩
      have h := congrArg (fun z : Int => (m : Int) * z)
        (show a = (a.toNat : Int) - ((-a).toNat : Int) by omega)
      simp only [Int.mul_sub] at h
      simp only [Int.neg_mul]
      omega
    · rintro ⟨u,v,h⟩
      refine ⟨(u : Int)-v,?_⟩
      simp only [Int.neg_mul] at h
      rw [Int.mul_sub]
      omega

def row (C : Conjunction n) (i : Fin C.length) : AffineTerm (n+(C.length+C.length)) :=
  let a := C.get i
  constraint a.kind ⟨renameRow n a.term.coefficients (Fin.castAdd _),a.term.constant⟩
    (coord ((i.castAdd C.length).natAdd n)) (coord ((i.natAdd C.length).natAdd n))

def equations (C : Conjunction n) : EquationSystem (n+(C.length+C.length)) :=
  (List.finRange C.length).map (row C)

theorem row_eval (C : Conjunction n) (i : Fin C.length) (x : Vec n) (u v : Vec C.length) :
    (row C i).value (pack x (pack u v)) =
      match (C.get i).kind with
      | .weak => (C.get i).term.value x + u i
      | .equal => (C.get i).term.value x
      | .congruence m => (C.get i).term.value x + -(m : Int)*u i + (m : Int)*v i := by
  unfold row
  dsimp only
  cases h : (C.get i).kind <;>
    simp only [constraint,AffineTerm.value_add,AffineTerm.value_scale,coord_eval,
      pack_l,pack_r] <;> simp only [AffineTerm.value,affine_rename,pack_l]

theorem equations_spec (C : Conjunction n) (x : Vec n) :
    C.holds x ↔ imageAt (Fin.castAdd (C.length+C.length)) (Small.present (equations C)).holds x := by
  simp only [imageAt,Small.present_spec,EquationSystem.holds,equations,
    List.forall_mem_map,List.mem_finRange,forall_const]
  constructor
  · intro h
    have f (i : Fin C.length) := (constraint_spec (C.get i).kind ((C.get i).term.value x)).mp
      (h _ (List.get_mem ..))
    let u := fun i => Classical.choose (f i)
    let v := fun i => Classical.choose (Classical.choose_spec (f i))
    refine ⟨pack x (pack u v),fun i => ?_,funext fun j => pack_l ..⟩
    rw [row_eval]
    exact Classical.choose_spec (Classical.choose_spec (f i))
  · rintro ⟨z,ok,rfl⟩ a ha
    obtain ⟨x,y,rfl⟩ := splitVec z
    obtain ⟨u,v,rfl⟩ := splitVec y
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ha
    have hi := ok i
    rw [row_eval] at hi
    have eq : project (Fin.castAdd _) (pack x (pack u v)) = x := funext fun j => pack_l ..
    rw [eq]
    exact (constraint_spec ..).mpr ⟨u i,v i,hi⟩

end AckermannBVASS.Slack
