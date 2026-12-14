import Sites

namespace AckermannBVASS.Batch

structure Segment (d : Nat) where
  fixed : Effect d
  extra : Vec d
  skipped : List (Effect d)

def full (L : List (Segment d)) :=
  L.flatMap fun t => addEffect t.fixed (intVec t.extra) :: t.skipped

def columns (L : List (Segment d)) := L.map Segment.skipped
def excess (L : List (Segment d)) := sumList (L.map Segment.extra)
def baseline (L : List (Segment d)) := wordEffect (L.map Segment.fixed)
def reserve (L : List (Segment d)) := wordMagnitude (L.map Segment.fixed)

theorem decompose (L : List (Segment d)) (j : Fin d) :
    wordEffect (full L) j = baseline L j + (excess L j : Int) + wordEffect (columns L).flatten j := by
  induction L with
  | nil => simp [full,baseline,columns,excess,wordEffect,sumList]
  | cons t L ih =>
    simp only [full,columns,baseline,excess,List.flatMap_cons,List.map_cons,List.flatten_cons,
      wordEffect_append,wordEffect_cons,List.cons_append,sumList_cons,addEffect,intVec,add,
      Int.natCast_add] at ih ⊢
    omega

theorem erase (L : List (Segment d)) (t : Trace x (full L) y) (u : Effect d)
    (le : ∀ j, x j + (reserve L : Int) + (excess L j : Int) ≤ u j) :
    prefixSafe u (columns L).flatten := by
  induction L generalizing x u with
  | nil =>
    intro a b eq j
    simp [columns] at eq
    have pos := t.start_nonneg j
    have := le j
    simp [eq.1,wordEffect]
    omega
  | cons s L ih =>
    simp only [full,List.flatMap_cons,List.cons_append] at t
    cases t with
    | cons _ tail =>
      obtain ⟨first,rest⟩ := Scheme.trace_split (u := s.skipped) (v := full L) tail
      simp only [columns,List.map_cons,List.flatten_cons]
      have bound (j : Fin _) := le j
      simp only [reserve,wordMagnitude,List.map_cons,List.sum_cons,excess,sumList_cons,
        add,Int.natCast_add] at bound
      have enough (j : Fin _) : x j + (s.fixed j + (s.extra j : Int)) ≤ u j := by
        have := bound j
        have := edge_abs_le s.fixed j
        have := Int.le_natAbs (a := s.fixed j)
        omega
      have a : prefixSafe u s.skipped := by
        intro l r eq j
        have := first.prefixSafe l r eq j
        have := enough j
        simp only [addEffect,intVec] at *
        omega
      have b : prefixSafe (addEffect u (wordEffect s.skipped)) (columns L).flatten := by
        refine ih rest _ (fun j => ?_)
        have := bound j
        have := edge_abs_le s.fixed j
        have := Int.le_natAbs (a := s.fixed j)
        simp only [addEffect,intVec,reserve,wordMagnitude,excess]
        omega
      exact ((Trace.of_prefixSafe a).append (Trace.of_prefixSafe b)).prefixSafe

theorem prefix_bound (L : List (Segment d)) (t : Trace (intVec (zero d)) (full L) y)
    (le : reserve L ≤ A) :
    prefixSafe (fun j => (A : Int) + (excess L j : Int)) (columns L).flatten := by
  apply erase L t
  intro j
  simp [intVec,zero]
  omega

variable {G : Rank.Grammar Q d} {p : Q} {b s : Vec d}

theorem represents (R : Record G p b s) (L : List (Segment d)) (y : Vec d)
    (active : (collect R.sites).member (excess L))
    (inside : dominates y (add b s))
    (pay : ∀ j, baseline L j = (b j : Int) + (s j : Int) + R.eta j)
    (le : reserve L ≤ R.A)
    (trace : Trace (intVec (zero d)) (full L) (intVec y))
    (walks : ∀ k, h ≤ k+1 → PortVisit.accommodates (portsAt R.ports k) (columns L)) :
    R.represents h y := by
  intro k hk
  let r : GroupRow d := ⟨zero d,subtract y (add b s),excess L,columns L⟩
  refine ⟨r,⟨⟨walks k hk,?_,?_⟩,active⟩,rfl,?_⟩
  · have he : r.entry R.A = fun j => (R.A : Int) + (excess L j : Int) := by
      funext j
      simp [r,GroupRow.entry,zero]
    rw [he]
    exact prefix_bound L trace le
  · intro j
    have out := congrFun trace.output j
    have := decompose L j
    have := pay j
    have := inside j
    simp only [r,intVec,addEffect,zero,subtract,add] at *
    omega
  · exact (add_subtract_eq inside).symm

end AckermannBVASS.Batch
