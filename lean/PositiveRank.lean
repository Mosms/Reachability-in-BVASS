import CoreNetwork

namespace AckermannBVASS.Dimension
open Rows Rank Residue

theorem cycle_zero (rank : Bound T 0) (path : EffectWalk (Tail.edge T) p p w) :
    wordEffect w = fun _ => 0 := by
  obtain ⟨L,len,g⟩ := rank
  have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero len)
  subst L
  obtain ⟨k,ne,s⟩ := g _ _ path
  funext j
  have s' := annihilate (h := unitCoeff j 1) (by simp) s
  rw [Eliminate.dot_unit,Int.one_mul] at s'
  exact (Int.mul_eq_zero.mp s').resolve_left ne

theorem positive_rank {T : Table D (d+1) q} (strong : Strong T) (s : side T p)
    (hx : Cofinal (system T) p) (rank : Bound T r) : 0 < r := by
  by_cases z : r = 0
  · subst r
    obtain ⟨u,v,a,e⟩ := s
    obtain ⟨w,path⟩ := strong v u
    obtain ⟨x,hx',_⟩ := hx (zero _)
    obtain ⟨y,hy,hi⟩ := hx (fun j => x j + 1)
    have eq (t) (ht : Reach (system T) p t) :
        (a 0 + (t 0 : Int)) + wordEffect w 0 = 0 := by
      have step : Tail.edge T u v (addEffect a (intVec t)) :=
        .inr ⟨p,a,t,e,.start (.inl ht),rfl⟩
      have h := cycle_zero rank (.cons step path)
      rw [wordEffect_cons] at h
      exact congrFun h 0
    have := eq x hx'
    have := eq y hy
    have g : x 0 + 1 ≤ y 0 := hi 0
    omega
  omega

theorem monotone {T : Table D d q} {U : Table D' d m} (rank : Bound T r) (s : Fin m → Fin q)
    (edges : ∀ p l a, Tail.edge U p l a → Tail.edge T (s p) (s l) a) : Bound U r := by
  obtain ⟨L,len,g⟩ := rank
  refine ⟨L,len,?_⟩
  have walks {p l w} (h : EffectWalk (Tail.edge U) p l w) :
      EffectWalk (Tail.edge T) (s p) (s l) w := by
    induction h with
    | nil => exact .nil
    | cons e _ ih => exact .cons (edges _ _ _ e) ih
  exact fun _ _ h => g _ _ (walks h)

theorem active_bound (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
    (bin : Binary (system T)) (rank : Bound T r) : Bound (Active.table solve le T) r :=
  monotone rank id (by rw [Active.same_edges solve le T bin]; exact fun _ _ _ h => h)

end AckermannBVASS.Dimension
