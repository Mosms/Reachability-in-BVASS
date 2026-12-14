import PathEnvelope

namespace AckermannBVASS.Joint
open Inventory Eliminate

variable {H : Fin m → Effect d} {i j : Fin d → Fin n} {g : Effect d}
    {L : LinearChart n} {h : Effect d}

theorem scaled (h a : Effect d) (k : Nat) : dot h (scaleEffect k a) = (k : Int) * dot h a :=
  (functional h).mul _ _

theorem drift (ins : Inside H i j g L) (sep : Separator id H h) (c : Vec L.2.length) :
    0 ≤ dot h (delta i j (monoidSum L.2 c)) := by
  let b := dot h (addEffect (delta i j L.1) g)
  let k := b.natAbs+1
  obtain ⟨z,nz,eq⟩ := ins _ ⟨fun l => k * c l,rfl⟩
  have ok := sep.cone _ nz
  rw [eq,monoidSum_mul,add_delta,mul_delta,Restrict.eval_add,Restrict.eval_add,
    scaled] at ok
  apply Int.le_of_not_gt
  intro lt
  have le := Int.mul_le_mul_of_nonneg_left
    (show dot h (delta i j (monoidSum L.2 c)) ≤ -1 by omega) (Int.natCast_nonneg k)
  have eqb : b = dot h (delta i j L.1) + dot h g := Restrict.eval_add .. 
  rw [Int.mul_neg_one] at le
  unfold k at *
  omega

theorem flat (ins : Inside H i j g L) (sep : Separator id H h)
    (low : ¬ 0 < dot h (delta i j (periodSum L.2))) (hx : L.holds x) :
    dot h (delta i j x) = dot h (delta i j L.1) := by
  obtain ⟨c,rfl⟩ := hx
  let k := (List.ofFn c).sum
  have le (i : Fin L.2.length) : c i ≤ k := Siblings.summand (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let u : Vec L.2.length := fun i => k - c i
  have eq : (fun i => c i + u i) = fun _ => k * (1 : Nat) := by
    funext i
    have := le i
    unfold u; omega
  have e := congrArg (monoidSum L.2) eq
  rw [monoidSum_add,monoidSum_mul] at e
  have f := congrArg (fun z => dot h (delta i j z)) e
  change dot h (delta i j (add _ _)) = dot h (delta i j (nsmul k (periodSum L.2))) at f
  rw [add_delta,mul_delta,Restrict.eval_add,scaled] at f
  have l := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) (Int.le_of_not_gt low)
  have := drift ins sep c
  have := drift ins sep u
  rw [add_delta,Restrict.eval_add]
  omega

theorem direction (ins : Inside H i j g L) (hs : Strict H (delta i j (periodSum L.2)))
    (dir : PositiveDirection L.2 w) : Strict H (delta i j w) := by
  obtain ⟨c,pos,rfl⟩ := dir
  refine ⟨lattice ins c,fun h sep => ?_⟩
  let v : Vec L.2.length := fun i => c i - 1
  have eq : c = fun i => 1 + v i := by
    funext i; have := pos i; unfold v; omega
  have e : monoidSum L.2 c = add (periodSum L.2) (monoidSum L.2 v) := by
    exact (congrArg (monoidSum L.2) eq).trans (monoidSum_add ..)
  rw [e,add_delta,Restrict.eval_add]
  exact Int.add_pos_of_pos_of_nonneg (hs.2 _ sep) (drift ins sep v)

theorem tail {V : OrdinaryVASS d} (conn : Strong V) (h : Strict V.generators a)
    (o : Fin V.states) : TailEffect V.edge o V.generators a := by
  obtain ⟨k,hk,u,pos,eq⟩ := h.weights
  obtain ⟨_,tour,lat⟩ := V.generator_tour o conn
  exact tailEffect_of_tour tour lat h.1 k hk (intVec u)
    (fun i => Int.ofNat_lt.mpr (pos i)) eq

end AckermannBVASS.Joint
