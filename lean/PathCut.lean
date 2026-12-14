import PathCases

namespace AckermannBVASS.Joint
open Relations

variable (V : OrdinaryVASS d) (ok : Rank V r)
  (p q : Fin V.states) (i j : Fin d → Fin n)
local notation "atom0" => atom V ok p q i j

theorem within (L : List (Fin V.states)) (le : L.length < V.states) :
    Express atom0 (fun x => Within V L p (project i x) q (project j x)) := by
  unfold Within
  apply indexed
  intro u
  apply indexed
  intro v
  apply guard
  apply guard
  exact simple (atom _ (rank V L ok) u v i j) (.right _ (.right _ le))

variable (C : Cut V)

theorem bridge (u l : Fin C.left.length) (b v : Fin C.right.length) :
    Express atom0 (fun x => ∃ y z,
      Path (induced V C.left).graph u (project i x) l y ∧
      AckermannBVASS.step V.graph (C.left.get l) (C.right.get b) y z ∧
      Path (induced V C.right).graph b z v (project j x)) := by
  let f := Fin.castAdd (d+d) (n := n)
  let g := Fin.natAdd n (m := d+d)
  let U := atom _ (rank V C.left ok) u l (f ∘ i) (g ∘ Fin.castAdd d)
  let W := atom _ (rank V C.right ok) b v (g ∘ Fin.natAdd d) (f ∘ j)
  let P := (transition V (C.left.get l) (C.right.get b)).rename g
  apply (two (a := atom0) U W (.right _ (.right _ C.l)) (.right _ (.right _ C.r)) P).congr
  intro x
  have pair (y z : Vec d) :
      P.holds (pack x (pack y z)) ∧ U.test.holds (pack x (pack y z)) ∧ W.test.holds (pack x (pack y z)) ↔
      Path (induced V C.left).graph u (project i x) l y ∧
      AckermannBVASS.step V.graph (C.left.get l) (C.right.get b) y z ∧
      Path (induced V C.right).graph b z v (project j x) := by
    simp only [P,Presburger.rename_correct,U,W,holds,f,g,Function.comp_def,pack_r,transition_spec]
    unfold project
    simp only [pack_l,pack_r]
    exact and_left_comm
  constructor
  · rintro ⟨w,h⟩
    obtain ⟨y,z,rfl⟩ := splitVec w
    exact ⟨y,z,(pair y z).mp h⟩
  · rintro ⟨y,z,h⟩
    exact ⟨_,(pair y z).mpr h⟩

theorem separate (no : ¬ Strong V) : Express atom0 (atom0).test.holds := by
  obtain ⟨S⟩ := cut V no
  have h : Express atom0 (fun x => crossing S p (project i x) q (project j x)) := by
    let X := fun x => ∃ u l b v, S.left.get u = p ∧ S.right.get v = q ∧
      ∃ y z, Path (induced V S.left).graph u (project i x) l y ∧
      AckermannBVASS.step V.graph (S.left.get l) (S.right.get b) y z ∧
      Path (induced V S.right).graph b z v (project j x)
    have hX : Express atom0 X :=
      indexed fun u => indexed fun l => indexed fun b => indexed fun v =>
        guard _ (guard _ (bridge V ok p q i j S u l b v))
    apply hX.congr
    intro x
    constructor
    · rintro ⟨u,l,b,v,s,t,y,z,h,e,g⟩
      exact ⟨_,y,_,z,⟨u,l,s,rfl,h⟩,e,⟨b,v,rfl,t,g⟩⟩
    · rintro ⟨_,y,_,z,⟨u,l,s,rfl,h⟩,e,⟨b,v,rfl,t,g⟩⟩
      exact ⟨u,l,b,v,s,t,y,z,h,e,g⟩
  exact ((within V ok p q i j S.left S.l).or
    ((within V ok p q i j S.right S.r).or h)).congr (fun x => (cut_spec S p q _ _).symm)

end AckermannBVASS.Joint
