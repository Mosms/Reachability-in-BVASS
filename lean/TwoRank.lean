import NormalEngine
namespace AckermannBVASS.Joint.PlaneRank
open Dimension Eliminate

theorem same_line {L : List (Effect d)} (len : L.length ≤ 1) (hx : Span L x) (hy : Span L y) :
    parallel x y := by
  apply from_span hx
  intro u hu
  apply Dimension.flip
  apply from_span hy
  intro v hv
  have eq : v = u := by
    match L with
    | [] => contradiction
    | [_] => simp at hu hv; exact hv.trans hu.symm
    | _::_::_ => simp at len
  subst v
  exact fun i j => Int.mul_comm ..

variable {V : OrdinaryVASS d} {i j : Fin d}

def Determines (V : OrdinaryVASS d) (i j : Fin d) :=
  ∀ p w, EffectWalk V.edge p p w → wordEffect w i = 0 → wordEffect w j = 0 →
    wordEffect w = fun _ => 0

def Linked (V : OrdinaryVASS d) (i j : Fin d) :=
  ∃ a b : Int, a ≠ 0 ∧ ∀ p w, EffectWalk V.edge p p w → a * wordEffect w i = b * wordEffect w j

theorem alternative (rank : Rank V 2) (live : Effective.active V) (i j : Fin d) :
    Determines V i j ∨ Linked V i j := by
  classical
  by_cases yes : Determines V i j
  · exact .inl yes
  right
  unfold Determines at yes
  simp only [Classical.not_forall] at yes
  obtain ⟨p,w,path,zi,zj,nz⟩ := yes
  obtain ⟨L,len,gen⟩ := rank
  obtain ⟨k,ne,h⟩ := gen _ _ path
  have pivot : ∃ g ∈ L, g j ≠ 0 := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨q,u,walk,moved⟩ := live j
    obtain ⟨r,nr,hu⟩ := gen _ _ walk
    have zero := annihilate (h := unitCoeff j 1) (fun g m => by
      rw [dot_unit,Int.one_mul]; exact Classical.byContradiction (fun ng => bad ⟨g,m,ng⟩)) hu
    rw [dot_unit,Int.one_mul] at zero
    exact Int.mul_ne_zero nr moved zero
  obtain ⟨g,m,ng⟩ := pivot
  obtain ⟨A,B,rfl⟩ := List.append_of_mem m
  simp only [List.length_append,List.length_cons] at len
  let row := unitCoeff j 1
  have a := reduce_span (h := row) h
  have coord : ∃ l, wordEffect w l ≠ 0 := by
    apply Classical.byContradiction
    intro no
    exact nz (funext fun l => Classical.byContradiction fun ng => no ⟨l,ng⟩)
  obtain ⟨l,hl⟩ := coord
  have nonzero : cancel row g (scale k (wordEffect w)) l ≠ 0 := by
    simp only [cancel,row,dot_unit,Int.one_mul,scale,zj,Int.mul_zero,Int.zero_mul,Int.sub_zero]
    exact Int.mul_ne_zero ng (Int.mul_ne_zero ne hl)
  have null : cancel row g (scale k (wordEffect w)) i = 0 := by
    simp [cancel,row,dot_unit,scale,zi,zj]
  refine ⟨g j,g i,ng,?_⟩
  intro q u walk
  obtain ⟨r,nr,t⟩ := gen _ _ walk
  have line := same_line (by simp only [List.length_map,List.length_append]; omega) a
    (reduce_span (h := row) t) i l
  rw [null,Int.zero_mul] at line
  have z := (Int.mul_eq_zero.mp line).resolve_left nonzero
  simp only [cancel,row,dot_unit,Int.one_mul,scale] at z
  have e : r*(g j * wordEffect u i - g i * wordEffect u j) = 0 := by
    rw [Int.mul_sub,Int.mul_left_comm r (g j),Int.mul_left_comm r (g i),
      Int.mul_comm (g i)]
    exact z
  have := (Int.mul_eq_zero.mp e).resolve_left nr
  omega
end AckermannBVASS.Joint.PlaneRank
