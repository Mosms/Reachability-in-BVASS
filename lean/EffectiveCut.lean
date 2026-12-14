import EffectiveCases

namespace AckermannBVASS.Joint.Effective
open Relations

def linked (V : OrdinaryVASS d) (p q : Fin V.states) :=
  !(words V p q V.states).isEmpty

theorem linked_spec (V : OrdinaryVASS d) (p q : Fin V.states) :
    linked V p q = true ↔ ∃ u, EffectWalk V.edge p q u := by
  simp only [linked,Bool.not_eq_true',List.isEmpty_eq_false_iff]
  constructor
  · intro h
    cases e : words V p q V.states with
    | nil => contradiction
    | cons w ws => exact ⟨w,((words_spec ..).mp (by rw [e]; simp)).2⟩
  · rintro ⟨u,h⟩
    obtain ⟨w,l,g⟩ := Restrict.shorten h
    have m := (words_spec ..).mpr ⟨l,g⟩
    intro e; rw [e] at m; contradiction

def strong (V : OrdinaryVASS d) :=
  (List.finRange V.states).all fun p => (List.finRange V.states).all (linked V p)

theorem strong_spec (V : OrdinaryVASS d) : strong V = true ↔ Strong V := by
  simp [strong,List.all_eq_true,linked_spec,Strong]

def cut (V : OrdinaryVASS d) (no : ¬ Strong V) : Cut V := by
  let L := List.finRange V.states
  let f := fun p => L.any (fun q => !(linked V p q))
  have ex : ∃ p ∈ L, f p = true := by
    unfold Strong at no
    obtain ⟨p,h⟩ := Classical.not_forall.mp no
    obtain ⟨q,hq⟩ := Classical.not_forall.mp h
    exact ⟨p,List.mem_finRange _,List.any_eq_true.mpr ⟨q,List.mem_finRange _,
      by simp [Bool.eq_false_iff,linked_spec,hq]⟩⟩
  let z := pick L f ex
  let p := z.val
  let t := pick _ _ (List.any_eq_true.mp z.property.2)
  let q := t.val
  have hp : linked V p p = true := (linked_spec ..).mpr ⟨_,.nil⟩
  have hq : linked V p q = false := Bool.not_eq_true' _ |>.mp t.property.2
  have lt (f : Fin V.states → Bool) (a : Fin V.states) (ha : f a = false) :
      ((List.finRange V.states).filter f).length < V.states := by
    obtain ⟨u,v,eq⟩ := List.append_of_mem (List.mem_finRange a)
    have e := congrArg List.length eq
    simp at e
    rw [eq,List.filter_append,List.filter_cons_of_neg (by simp [ha]),List.length_append]
    have := List.length_filter_le f u
    have := List.length_filter_le f v
    omega
  refine ⟨(List.finRange _).filter (fun i => !(linked V p i)),(List.finRange _).filter
    (fun i => linked V p i),lt _ p (by simp [hp]),
    lt _ q (hq),?_,?_⟩
  · intro i; cases e : linked V p i <;> simp [e]
  · simp only [List.mem_filter,List.mem_finRange,true_and,linked_spec]
    rintro i j a e ⟨w,g⟩
    exact ⟨_,g.append (.cons e .nil)⟩

variable (V : OrdinaryVASS d) (ok : Rank V r)
  (p q : Fin V.states) (i j : Fin d → Fin n)
local notation "atom0" => atom V ok p q i j

def within (L : List (Fin V.states)) (le : L.length < V.states) :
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

def bridge (u l : Fin C.left.length) (b v : Fin C.right.length) :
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

def separate (no : ¬ Strong V) : Express atom0 (atom0).test.holds := by
  let S := cut V no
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

end AckermannBVASS.Joint.Effective


