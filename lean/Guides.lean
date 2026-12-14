import FiniteSpines
namespace AckermannBVASS.Executable
open Rows Rank Batch Inventory LabelWord Dimension

structure Guide (T : Table D d q) where
  k : Nat
  path : ∀ p r, {w // EffectWalk (short T k) p r w}
  tree : ∀ p, {x // Height.small (system T) k p x}

variable {T : Table D d q} {H : Fin m → Effect d} (C : Core T r H)
    (solve : Unary.Solver D d)

def guide (C : Core T r H) (solve : Unary.Solver D d) : Guide T := by
  let test := fun k => Joint.Effective.strong (graph solve T k)
  have hit : ∃ k, test k = true := by
    have each (i : Fin q) (j : Fin q) :
        ∃ N, ∀ k ≥ N, ∃ w, EffectWalk (graph solve T k).edge i j w := by
      obtain ⟨_,t⟩ := C.net.back i
      obtain ⟨N,h⟩ := eventuallyWalk solve T (t.append (C.net.out j))
      exact ⟨N,fun k le => ⟨_,h k le⟩⟩
    obtain ⟨K,g⟩ := Tail.uniform (List.finRange q) (fun i => Tail.uniform (List.finRange q) (each i))
    exact ⟨K,(Joint.Effective.strong_spec ..).mpr
      (fun i j => g K (Nat.le_refl _) i (List.mem_finRange _) j (List.mem_finRange _))⟩
  let n := Joint.seek test hit
  let k := max n.val (height T)
  refine ⟨k,fun p r => ?_,fun p => ?_⟩
  · let z := Joint.route (graph solve T n.val) p r ((Joint.Effective.strong_spec ..).mp n.property)
    exact ⟨_,grow (Nat.le_max_left ..) (extendsWalk solve T z.property.2)⟩
  · let A := Store.bounded T p
    have ex : (Height.witness solve A).isSome = true := by
      obtain ⟨x,h,_⟩ := C.net.cofinal p (zero d)
      exact (Height.witness_spec ..).mpr (Store.productive solve h)
    match e : Height.witness solve A with
    | none => rw [e] at ex; contradiction
    | some x =>
      refine ⟨x,?_⟩
      obtain ⟨t,rt,v,l⟩ := (Height.roots_spec ..).mp (Height.witness_sound _ _ e)
      exact ⟨t,rt,v,Nat.le_trans l (Nat.le_max_right ..)⟩

abbrev G (T : Table D d q) (k : Nat) := grammar (system T) (Height.small (system T) k)

variable (g : Guide T)

theorem liftShort {p s : Fin q} {u : List (Effect d)} (h : EffectWalk (short T k) p s u) :
    EffectWalk (edge (G T k) 0) p s u :=
  admitWalk (fun _ _ h => h) h

def Guide.visits (p : Fin q) (L : List (Fin q)) : List (PortVisit (edge (G T g.k) 0) p) :=
  L.map fun i => ⟨i,(g.path p i).val,(g.path i p).val,
    liftShort (g.path p i).property,liftShort (g.path i p).property⟩

theorem Guide.states (p : Fin q) (L : List (Fin q)) :
    (g.visits p L).map PortVisit.state = L := by simp [Guide.visits,Function.comp_def]

end AckermannBVASS.Executable
