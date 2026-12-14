import PathBatch
import AccessTest

namespace AckermannBVASS.Joint
open Eliminate

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

theorem ready (ok : Rank V r) (good : Open V p q i j L ret) :
    Ready (atom V ok p q i j) L := by
  classical
  refine ⟨eventually ok good,?_⟩
  intro N anchor
  obtain ⟨K,cover⟩ := residual good N
  let W := boundedWords (V.edges.map Edge.update) K
  let U := boundedWords (List.finRange V.states) K
  let S := W.filter fun w => decide (Strict V.generators (surplus i j (mid L N) w))
  have cert (w : {w // w ∈ S}) : Strict V.generators (surplus i j (mid L N) w.val) :=
    of_decide_eq_true (List.mem_filter.mp w.property).2
  let f := fun w u => Classical.choose (batch ok good N anchor (cert w) u)
  let M := S.attach.flatMap fun w => U.map (f w)
  refine ⟨M,?_,?_⟩
  · intro c m
    obtain ⟨w,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact (Classical.choose_spec (batch ok good N anchor (cert w) u)).1
  · intro x hx run
    obtain ⟨w,ports,l,k,path,strict,b,h,g⟩ := cover x hx run
    have hw : w ∈ S := List.mem_filter.mpr ⟨(boundedWords_correct ..).mpr
      ⟨l,V.walk_symbols path⟩,decide_eq_true strict⟩
    have hu : ports ∈ U := (boundedWords_correct ..).mpr ⟨k,fun _ _ => List.mem_finRange _⟩
    let a : {w // w ∈ S} := ⟨w,hw⟩
    exact ⟨f a ports,List.mem_flatMap.mpr ⟨a,List.mem_attach ..,List.mem_map.mpr ⟨ports,hu,rfl⟩⟩,
      (Classical.choose_spec (batch ok good N anchor (cert a) ports)).2 x ⟨hx,b,h,g⟩⟩

theorem gate (V : OrdinaryVASS d) (ok : Rank V r) (p q : Fin V.states) (i j : Fin d → Fin n) :
    ∃ P, Gate (atom V ok p q i j) P := by
  by_cases conn : Strong V
  · obtain ⟨ret,back⟩ := conn q p
    refine ⟨envelope V.generators i j (wordEffect ret),fun x => necessary i j back,?_⟩
    intro L incl
    have ins : Inside V.generators i j (wordEffect ret) L :=
      fun x hx => (envelope_spec ..).mp (incl x hx)
    by_cases f : meets V p i L (target V i L) = true
    · by_cases b : meets V.reversed q j L (target V.reversed j L) = true
      · rcases classify (p := p) (q := q) ok conn ins with red | hs
        · exact .inl red
        exact .inr (ready ok (ret := ret) ⟨conn,back,ins,(test_spec _ _ _ _ conn).mp f,
          (test_spec _ _ _ _ (backwards conn)).mp b,hs⟩)
      exact .inl (reduceFailure V.reversed q p j i _ rfl (reversed_rank ok)
        (fun _ => (V.reversed_path ..).symm) _ (fun h => b ((meets_spec ..).mpr h)))
    exact .inl (reduceFailure V p q i j _ rfl ok (fun _ => Iff.rfl) _
      (fun h => f ((meets_spec ..).mpr h)))
  · obtain ⟨cases,spec⟩ := separate V ok p q i j conn
    exact ⟨.all [],fun _ _ => by simp [Presburger.all_correct],fun _ _ => .inl ⟨cases,fun x _ => spec x⟩⟩

theorem gates : Gates := by
  rintro n ⟨⟨d,V,p,q,i,j⟩,r,h⟩
  exact gate V h p q i j

end AckermannBVASS.Joint
