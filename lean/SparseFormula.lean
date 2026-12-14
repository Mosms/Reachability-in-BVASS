import SparseGuard
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}
open Spine Relations Invariant Scheme
variable {U : Unary.Input D d q}


theorem segment_spec {W : Nat} (le : d ≤ D) (cost : ∀ t ∈ U, ∀ i, -(W : Int) ≤ t.edge.update i)
    (K : Nat) (p r : Fin q) (x y : Vec d) :
    (segments U W K le p r).rel x y ↔ Executes (priced (effects U) K) p r x y := by
  classical
  rw [segments,Form_union_rel]
  constructor
  · rintro ⟨L,h,g⟩
    obtain ⟨u,f⟩ := (guards ..).mp g
    have t := ((guessed L).path_executes_iff).mp ((path_spec (guessed L) p r le x y).mp u)
    apply restrict_exec t
    intro i j a e
    obtain ⟨⟨w,v⟩,m,eq⟩ := List.mem_map.mp e
    have l := (subset_sub h).subset m
    simp only [guesses,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq,
      Prod.mk.injEq] at l
    obtain ⟨z,hz,b,⟨_,bound⟩,rfl,rfl⟩ := l
    obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
    exact ⟨⟨_,hz,rfl,rfl,_,f _ m,rfl⟩,bound⟩
  · intro g
    let L := (guesses U W K).filter fun h => decide (h.1.label.atVec h.2)
    refine ⟨L,subset_mem (List.filter_sublist), (guards ..).mpr ⟨?_,?_⟩⟩
    · apply (path_spec (guessed L) p r le x y).mpr
      apply (guessed L).path_executes_iff.mpr
      apply restrict_exec g
      rintro i j a ⟨⟨w,h,rfl,rfl,v,m,rfl⟩,u⟩
      refine List.mem_map.mpr ⟨(w,v),List.mem_filter.mpr ⟨?_,decide_eq_true m⟩,rfl⟩
      refine List.mem_flatMap.mpr ⟨w,h,List.mem_map.mpr ⟨v,
        List.mem_filter.mpr ⟨(boxVectors_correct ..).mpr ?_,decide_eq_true u⟩,rfl⟩⟩
      intro i
      have := cost w h i
      have := u i
      simp only [addEffect,intVec] at this
      omega
    exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2

def openEdges (U : Unary.Input D d q) : Matrix D d q :=
  fun p r => Form.union (U.filter (fun t => t.edge.source == p && t.edge.target == r))
    fun t => t.label.action t.edge.update

theorem open_spec (U : Unary.Input D d q) (p r : Fin q) (x y : Vec d) :
    (openEdges U p r).rel x y ↔ freeEdge (effects U) p r x y := by
  simp only [openEdges,Form_union_rel,List.mem_filter,Bool.and_eq_true,beq_iff_eq,Form.action_spec]
  constructor
  · rintro ⟨t,⟨m,h,g⟩,v,e,z⟩
    refine ⟨_,⟨_,m,h,g,v,e,rfl⟩,fun i => ?_⟩
    have := z i
    simp only [addEffect,intVec]; omega
  rintro ⟨_,⟨_,m,h,g,v,e,rfl⟩,z⟩
  refine ⟨_,⟨m,h,g⟩,v,e,fun i => ?_⟩
  have := z i
  simp only [addEffect,intVec] at this; omega



def sparsePaths (U : Unary.Input D d q) (W K : Nat) (le : d ≤ D) :=
  unroll (segments U W K le) (openEdges U) q

theorem path_exec (U : Unary.Input D d q) (p r : Fin q) (x y : Vec d) :
    Path (Unary.graph U) p x r y ↔ Executes (effects U) p r x y := by
  constructor
  · intro h
    induction h with
    | nil => exact exec_id ..
    | cons e _ ih => exact (free_exec ((step_spec ..).mp e)).append ih
  rintro ⟨w,g,tr⟩
  induction g generalizing x with
  | nil =>
    have eq : y = x := intVec_injective (by rw [tr.output]; funext i; simp [wordEffect,addEffect])
    subst y; exact .nil
  | @cons i j a t w e _ ih =>
    cases tr with
    | cons _ tail =>
      let z := addEffect (intVec x) a
      let m : Vec d := fun i => (z i).toNat
      have eq : intVec m = z := funext fun k => Int.toNat_of_nonneg (tail.start_nonneg k)
      change AckermannBVASS.Trace z w _ at tail
      rw [← eq] at tail
      exact .cons ((step_spec ..).mpr ⟨_,e,fun k => congrFun eq k⟩) (ih m tail)

theorem sparse_spec (le : d ≤ D) (rank : Bound T 1) (s : Samples T (effects U) W A K)
    (cost : ∀ t ∈ U, ∀ i, -(W : Int) ≤ t.edge.update i)
    (p r : Fin q) (x y : Vec d) :
    (sparsePaths U W K le p r).rel x y ↔ Path (Unary.graph U) p x r y := by
  rw [path_exec]
  exact ⟨sparse_sound (fun _ _ _ _ h =>
    restrict_exec ((segment_spec le cost K ..).mp h) (fun _ _ _ e => e.1))
    (fun _ _ _ _ => (open_spec ..).mp),
    sparse_complete rank s (segment_spec le cost K) (fun _ _ _ _ => (open_spec ..).mpr)⟩

end AckermannBVASS.Joint.Effective.Geometric
