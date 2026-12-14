import Layout

namespace AckermannBVASS.Batch
open Rank

variable {G : Grammar Q d} {p : Q} {b s : Vec d}

inductive Matches : List (Site G p) → List (Segment d) → List (Effect d) → Prop where
  | nil : Matches [] [] []
  | cons {c : Site G p} (ok : c.colour.member z) (rest : Matches cs L as') :
      Matches (c::cs) (raw a z w :: L) (addEffect a (intVec c.colour.base) :: as')

theorem rebase {cs : List (Site G p)} (h : Matches cs L as') :
    ∃ L' : List (Segment d), L'.map Segment.fixed = as' ∧
      full L' = full L ∧ columns L' = columns L ∧ (collect cs).member (excess L') := by
  induction h with
  | nil =>
    exact ⟨[],rfl,rfl,rfl,by change sumList [] = zero d; funext j; simp [sumList,zero]⟩
  | @cons z cs L as' a w c ok _ ih =>
    obtain ⟨u,f,e,k,active⟩ := ih
    let v := subtract z c.colour.base
    let t : Segment d := ⟨addEffect a (intVec c.colour.base),v,w⟩
    have value : addEffect t.fixed (intVec t.extra) = addEffect a (intVec z) := by
      funext j
      have := c.colour.dominates_base z ok j
      simp only [t,v,addEffect,intVec,subtract]
      omega
    refine ⟨t::u,by simp [t,f],?_,?_,?_⟩
    · rw [show raw a z w :: L = [raw a z w] ++ L by rfl,full_append]
      change (addEffect t.fixed (intVec t.extra)::w) ++ full u =
        full [raw a z w] ++ full L
      rw [full_raw,value,e]
    · change w :: columns u = w :: columns L
      rw [k]
    · refine ⟨v,excess u,⟨z,ok,rfl⟩,active,?_⟩
      exact sumList_cons v (u.map Segment.extra)

structure Fits (R : Record G p b s) (h : Nat) (y : Vec d) (L : List (Segment d)) where
  fixed : List (Effect d)
  labels : Matches R.sites L fixed
  amount : ∀ j, wordEffect fixed j = (b j : Int) + (s j : Int) + R.eta j
  bound : wordMagnitude fixed ≤ R.A
  inside : dominates y (add b s)
  walks : ∀ k, h ≤ k+1 → PortVisit.accommodates (portsAt R.ports k) (columns L)

theorem of_trace {R : Record G p b s} (f : Fits R h y L)
    (trace : Trace (blank d) (full L) (intVec y)) : R.represents h y := by
  obtain ⟨u,fixed,eq,cs,active⟩ := rebase f.labels
  apply represents R u y active f.inside
  · unfold baseline
    rw [fixed]
    exact f.amount
  · unfold reserve
    rw [fixed]
    exact f.bound
  · rwa [eq]
  · rw [cs]
    exact f.walks

theorem of_pruning {R : Record G p b s} {S : System P d} {t u : Tree d P}
    (pr : t.Pruning u) (valid : t.Valid S)
    (fits : ∀ L, Layout (SpineEdge S) u L → Trace (blank d) (full L) (intVec t.root.2) →
      Nonempty (Fits R h t.root.2 L)) : R.represents h t.root.2 := by
  obtain ⟨L,shape,tr⟩ := layout pr valid
  obtain ⟨f⟩ := fits L shape tr
  exact of_trace f tr

end AckermannBVASS.Batch
