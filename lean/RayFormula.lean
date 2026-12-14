import RayPump
namespace AckermannBVASS.SideLayers
open Rows Rank Residue Dimension Relations Siblings
variable {T : Table D d q}

def ray (D : Nat) (b c : Vec d) : Form D d :=
  ⟨[⟨d,id,Joint.inChart (b,[c]),[]⟩],by simp [PathFormula.BoundedDimension]⟩

theorem ray_spec (D : Nat) (b c x : Vec d) :
    (ray D b c).atVec x ↔ ∃ n, x = rayPoint b c n := by
  have eq (f : Fin [c].length → Nat) : add b (monoidSum [c] f) = rayPoint b c (f 0) := by
    funext j
    simp [monoidSum,List.ofFn_succ,add,rayPoint]
  constructor
  · rintro ⟨u,h,v,s,g,_⟩
    obtain rfl := List.mem_singleton.mp h
    obtain ⟨f,e⟩ := (Joint.inChart_spec (b,[c]) v).mp g
    exact ⟨_,(funext s).trans (e.trans (eq f))⟩
  · rintro ⟨n,rfl⟩
    exact ⟨_,List.mem_cons_self,_,fun _ => rfl,(Joint.inChart_spec (b,[c]) _).mpr
      ⟨fun _ => n,(eq (fun _ => n)).symm⟩,by simp⟩

theorem PumpAt.reach (P : PumpAt T p) (h : Reach (system T) p x) (n : Nat) :
    Reach (system T) p (rayPoint x P.c n) := by
  induction n with
  | zero => simpa [show rayPoint x P.c 0 = x by funext j; simp [rayPoint]]
  | succ n ih =>
    have t := P.path.translate (b := intVec (rayPoint x P.c n)) (fun _ => by simp [intVec])
    refine Tail.extend ih ⟨_,P.walk,?_⟩
    rw [show addEffect (intVec (zero d)) (intVec (rayPoint x P.c n)) =
        intVec (rayPoint x P.c n) by funext j; simp [intVec,addEffect,zero],
      show addEffect (intVec P.c) (intVec (rayPoint x P.c n)) =
        intVec (rayPoint x P.c (n+1)) by
        funext j; simp [intVec,addEffect,rayPoint,Nat.succ_mul]; omega] at t
    exact t

structure Bank (T : Table D d q) (p : Fin q) where
  form : Form D d
  bound : Nat
  safe : ∀ x, form.atVec x → Reach (system T) p x
  rest : side T p → ∀ x, Reach (system T) p x → ¬ form.atVec x → ∀ j, x j ≤ bound

def bank (solve : Unary.Solver D d) (i : Fin d) (strong : Strong T)
    (rank : Bound T 1) (bin : Binary (system T)) (cof : ∀ p, Cofinal (system T) p)
    (p : Fin q) : Bank T p := by
  by_cases test : Active.test solve T p = true
  · have s := (Active.test_spec ..).mp test
    let P := pump solve strong s (cof p)
    let L := Modular.representatives (P.c i) T i solve p (P.pos i)
    refine ⟨Form.union L (fun x => ray D x P.c),(L.map norm).sum,?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,a⟩ := (Form.union_spec ..).mp hx
      obtain ⟨n,rfl⟩ := (ray_spec ..).mp a
      exact P.reach (Modular.valid _ _ _ _ _ _ hy) n
    intro _ x hx no j
    obtain ⟨y,hy,eq⟩ := Modular.complete _ _ i p (P.pos i) solve bin hx
    have valid := Modular.valid _ _ i p (P.pos i) solve hy
    have e : wordEffect P.word = intVec P.c := by
      rw [P.path.output]
      funext j; simp [addEffect,intVec,zero]
    by_cases le : y i ≤ x i
    · exact False.elim (no ((Form.union_spec ..).mpr ⟨y,hy,(ray_spec ..).mpr
        (residue_ray (P.pos i) (side_line rank strong s P.walk e hx valid i) eq le)⟩))
    obtain ⟨n,en⟩ := residue_ray (P.pos i) (side_line rank strong s P.walk e valid hx i)
      eq.symm (by omega)
    have b : y j ≤ (L.map norm).sum := Nat.le_trans (norm_covers y j)
      (summand (List.mem_map.mpr ⟨y,hy,rfl⟩))
    rw [en] at b
    exact Nat.le_trans (Nat.le_add_right ..) b
  · exact ⟨Form.union ([] : List Nat) (fun _ => Form.trivial D d),0,
      by simp [Form.union_spec],fun s => False.elim (test ((Active.test_spec ..).mpr s))⟩
end AckermannBVASS.SideLayers
