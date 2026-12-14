import EffectiveBatch
namespace AckermannBVASS.Joint
open Eliminate

structure Package (a : Atom n) (L : LinearChart n) where
  tail : a.check.Eventual L
  make : ∀ N, a.test.holds (L.advance N).1 →
    {menu : List (ProjectedBatch (L.advance N).1) //
      (∀ c ∈ menu, c.matches a.check) ∧
      ∀ x, (L.advance (N+2)).holds x → a.test.holds x →
        ∃ c ∈ menu, c.colour.member (project c.select x)}

theorem Package.ready (h : Package a L) : Ready a L :=
  ⟨h.tail,fun N anchor => ⟨_,(h.make N anchor).property⟩⟩

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

def package (ok : Rank V r) (good : Open V p q i j L ret) :
    Package (atom V ok p q i j) L := by
  refine ⟨eventually ok good,?_⟩
  intro N anchor
  let K := ceiling V p q i j L N
  let W := words V p q K
  let U := boundedWords (List.finRange V.states) K
  let check := fun (w : List (Effect d)) => (DualBasis.rows V.generators).all fun g =>
    decide (grade g.val (delta i j (mid L N)) < grade g.val (wordEffect w))
  let S := W.filter check
  have cert (w : {w // w ∈ S}) : Strict V.generators (surplus i j (mid L N) w.val) := by
    obtain ⟨m,t⟩ := List.mem_filter.mp w.property
    exact reserveStrict good ((words_spec ..).mp m).2
      (fun g h => of_decide_eq_true (List.all_eq_true.mp t g h))
  let f := fun w u => makeBatch ok good N anchor (cert w) u
  let M := S.attach.flatMap fun w => U.map fun u => (f w u).val
  refine ⟨M,?_,?_⟩
  · intro c m
    obtain ⟨w,_,h⟩ := List.mem_flatMap.mp m
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
    exact (f w u).property.1
  · intro x hx run
    obtain ⟨w,ports,l,k,path,strict,b,h,g⟩ := residualBound good N x hx run
    have chk : check w = true := by
      apply List.all_eq_true.mpr
      intro a _
      apply decide_eq_true
      have pos := strict.2 _ a.property
      rw [← surplus_eq i j (mid L N) w,grade_add,grade_eq a.val (surplus i j (mid L N) w)]
      omega
    have hw : w ∈ S := List.mem_filter.mpr ⟨(words_spec ..).mpr ⟨l,path⟩,chk⟩
    have hu : ports ∈ U := (boundedWords_correct ..).mpr ⟨k,fun _ _ => List.mem_finRange _⟩
    let a : {w // w ∈ S} := ⟨w,hw⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨a,List.mem_attach ..,List.mem_map.mpr ⟨ports,hu,rfl⟩⟩,
      (f a ports).property.2 x ⟨hx,b,h,g⟩⟩

end AckermannBVASS.Joint
