import Collinear
namespace AckermannBVASS.SideLayers
open Rows Rank Residue Dimension Relations
variable (solve : Unary.Solver D d) {T : Table D d q}

def pickPair (h : side T p) :
    {v : Fin q × Fin q × Effect d //
      rule (system T) [v.1,p] v.2.1 v.2.2 ∨ rule (system T) [p,v.1] v.2.1 v.2.2} := by
  let L := (twins T p).filter fun t => (Height.witness solve t.label).isSome
  have ex : ∃ t, t ∈ L := by
    obtain ⟨t,m,e⟩ := List.any_eq_true.mp ((Active.test_spec solve T p).mpr h)
    exact ⟨t,List.mem_filter.mpr ⟨m,e⟩⟩
  match e : L with
  | [] => simp at ex
  | t::ts =>
    have h := List.mem_filter.mp (show t ∈ L by rw [e]; simp)
    match f : Height.witness solve t.label with
    | none => have g := h.2; rw [f] at g; contradiction
    | some y =>
      exact ⟨(t.edge.source,t.edge.target,addEffect t.edge.update (intVec y)),
        (twins_spec ..).mp ⟨t,h.1,rfl,rfl,y,Height.witness_sound _ _ f,rfl⟩⟩

def high (cof : Cofinal (system T) p) (b : Vec d) :
    {x // Reach (system T) p x ∧ dominates x b} := by
  let F := Height.roots T (Height.bound T b) p
  have hit := (Height.cover_spec solve T p b).mpr (cof b)
  match e : Height.witness solve (Height.above F b) with
  | none => unfold Height.cover at hit; rw [e] at hit; contradiction
  | some y =>
    refine ⟨add b y,?_⟩
    have a := Height.witness_sound _ _ e
    rw [Height.above,Form.post_spec] at a
    obtain ⟨x,hx,h⟩ := a
    obtain ⟨z,hz,g⟩ := (Form.action_spec ..).mp h
    obtain rfl := (point_spec ..).mp hz
    have eq : x = add b y := by
      funext j
      have := g j
      simp [zero,negEffect,intVec] at this
      unfold add
      omega
    obtain ⟨t,rt,v,_⟩ := (Height.roots_spec ..).mp hx
    exact ⟨⟨t,by rw [rt,eq],v⟩,fun j => Nat.le_add_right ..⟩

structure PumpAt (T : Table D d q) (p : Fin q) where
  c : Vec d
  pos : ∀ j, 0 < c j
  word : List (Effect d)
  walk : EffectWalk (Tail.edge T) p p word
  path : Trace (intVec (zero d)) word (intVec c)

def pump (strong : Strong T) (s : side T p) (cof : Cofinal (system T) p) : PumpAt T p := by
  let v := pickPair solve s
  let a := v.val.2.2
  let r := Restrict.route solve (strong v.val.2.1 p)
  let u := r.val
  let b := fun j => (a j).natAbs + wordMagnitude u + 1
  let y := high solve (large_at cof (Restrict.route solve (strong p v.val.1)).property) b
  let z := addEffect a (intVec y.val)
  have e : Tail.edge T p v.val.2.1 z :=
    .inr ⟨_,_,_,v.property.symm,.start (.inl y.property.1),rfl⟩
  have big (j) : (wordMagnitude u : Int) < z j := by
    have h : b j ≤ y.val j := y.property.2 j
    unfold z addEffect intVec
    unfold b at h
    omega
  let c := fun j => (z j + wordEffect u j).toNat
  have pos (j) : 0 < z j + wordEffect u j := by
    have := big j
    have := wordEffect_abs_le u j
    omega
  refine ⟨c,fun j => by unfold c; have := pos j; omega,z::u,.cons e r.property,
    .cons (fun _ => by simp [zero,intVec]) ?_⟩
  rw [show addEffect (intVec (zero d)) z = z by funext j; simp [addEffect,intVec,zero],
    show intVec c = addEffect z (wordEffect u) from funext fun j =>
      Int.toNat_of_nonneg (Int.le_of_lt (pos j))]
  exact trace_from_wordMagnitude _ _ (fun j => Int.le_of_lt (big j))
end AckermannBVASS.SideLayers
