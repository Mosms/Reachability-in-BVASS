import ThinRank
import MultiLoops
namespace AckermannBVASS.Joint.PlaneRank
open Dimension Eliminate Planar.Paths.Rays
variable {V : OrdinaryVASS d} {i j : Fin d}

def Controls (V : OrdinaryVASS d) (i j : Fin d) :=
  ∀ l : Fin d, ∃ a b c : Int, a ≠ 0 ∧ ∀ p w, EffectWalk V.edge p p w →
    a * wordEffect w l = b * wordEffect w i + c * wordEffect w j

theorem line_control (L : List (Effect d)) (len : L.length ≤ 1) (j : Fin d) :
    ∃ i : Fin d, ∃ a : Int, ∃ b : Effect d, a ≠ 0 ∧
      ∀ x, Span L x → ∀ l, a*x l = b l*x i := by
  classical
  by_cases existsEntry : ∃ g ∈ L, ∃ i, g i ≠ 0
  · obtain ⟨g,m,i,h⟩ := existsEntry
    exact ⟨i,g i,g,h,fun x s l => by
      have u := same_line len (Span.unit m) s l i
      simpa [Int.mul_comm] using u⟩
  refine ⟨j,1,fun _ => 0,by decide,?_⟩
  intro x s l
  have z := annihilate (h := unitCoeff l 1) (fun g m => by
    rw [dot_unit,Int.one_mul]
    exact Classical.byContradiction (fun ne => existsEntry ⟨g,m,l,ne⟩)) s
  rw [dot_unit] at z
  simpa using z

theorem coordinates (rank : Rank V 2) (live : Effective.active V) (j : Fin d) :
    ∃ i, Controls V i j := by
  obtain ⟨L,len,gen⟩ := rank
  have pivot : ∃ g ∈ L, g j ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,u,walk,moved⟩ := live j
    obtain ⟨r,nr,hu⟩ := gen _ _ walk
    have z := annihilate (h := unitCoeff j 1) (fun g m => by
      rw [dot_unit,Int.one_mul]; exact Classical.byContradiction (fun ng => bad ⟨g,m,ng⟩)) hu
    rw [dot_unit,Int.one_mul] at z
    exact Int.mul_ne_zero nr moved z
  obtain ⟨g,m,ng⟩ := pivot
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  simp only [List.length_append,List.length_cons] at len
  let h := unitCoeff j 1
  obtain ⟨i,a,b,ne,H⟩ := line_control ((A++B).map (cancel h g))
    (by simp only [List.length_map,List.length_append]; omega) j
  refine ⟨i,fun l => ⟨a*g j,b l*g j,a*g l-b l*g i,Int.mul_ne_zero ne ng,?_⟩⟩
  intro p w t
  obtain ⟨k,nz,span⟩ := gen _ _ t
  have eq := H _ (reduce_span (h := h) span) l
  simp only [cancel,h,dot_unit,Int.one_mul,Dimension.scale] at eq
  apply Int.eq_of_mul_eq_mul_left nz
  grind

end AckermannBVASS.Joint.PlaneRank
