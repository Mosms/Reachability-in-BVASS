import Span

namespace AckermannBVASS.Dimension
open Rows Residue Directions Restrict
open Eliminate (dot Separator)

variable {T : Table D d q} {H : Fin m → Effect d} {h : Effect d}

theorem detects (N : Network T H) (tour : Tour N) (sep : Separator sel H h) :
    ∃ w, EffectWalk (Tail.edge T) N.origin N.origin w ∧ dot h (wordEffect w) ≠ 0 := by
  obtain ⟨c,visit⟩ := tour
  apply Classical.byContradiction
  intro no
  have zero (w) (hw : EffectWalk (Tail.edge T) N.origin N.origin w) : dot h (wordEffect w) = 0 :=
    Classical.byContradiction (fun ne => no ⟨w,hw,ne⟩)
  apply ((Eliminate.criterion ..).mp sep).2.2
  intro i
  let a : Effect m := fun _ => 1
  obtain ⟨B,hB⟩ := visit (fun _ => 0) a (fun _ => Int.le_refl _) (fun _ => by decide)
  obtain ⟨C,hC⟩ := visit (unitCoeff i 1) a (fun j => by unfold unitCoeff; split <;> decide)
    (fun _ => by decide)
  let k := max B C
  obtain ⟨u,hu,eu⟩ := hB k (Nat.le_max_left ..)
  obtain ⟨v,hv,ev⟩ := hC k (Nat.le_max_right ..)
  have x := zero u hu
  have y := zero v hv
  simp only [Int.zero_add] at eu
  rw [weightedEffect_add,Eliminate.column] at ev
  rw [eu,eval_add] at x
  rw [ev,eval_add,eval_add] at y
  omega

theorem pivot (N : Network T H) (tour : Tour N) (sep : Separator sel H h)
    (bound : Bound T r) :
    ∃ A g B, (A ++ g :: B : List (Effect d)).length ≤ r ∧ dot h g ≠ 0 ∧
      ∀ p w, EffectWalk (Tail.edge T) p p w →
        ∃ k : Int, k ≠ 0 ∧ Span (A ++ g :: B) (scale k (wordEffect w)) := by
  obtain ⟨L,len,span⟩ := bound
  have ex : ∃ g ∈ L, dot h g ≠ 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨w,walk,nz⟩ := detects N tour sep
    obtain ⟨k,ne,s⟩ := span _ _ walk
    have zero := annihilate (h := h) (fun g hg =>
      Classical.byContradiction fun ng => no ⟨g,hg,ng⟩) s
    have mul : dot h (scale k (wordEffect w)) = k * dot h (wordEffect w) :=
      (Eliminate.functional h).mul k _
    exact Int.mul_ne_zero ne nz (mul.symm.trans zero)
  obtain ⟨g,mem,nz⟩ := ex
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  exact ⟨A,g,B,len,nz,span⟩

theorem drop (N : Network T H) (tour : Tour N) (sep : Separator sel H h)
    (bound : Bound T r) (s : Fin l → Fin q) (v : Fin l → Int) :
    0 < r ∧ Bound (table s v h T) (r-1) := by
  obtain ⟨A,g,B,len,nz,span⟩ := pivot N tour sep bound
  simp only [List.length_append,List.length_cons] at len
  refine ⟨by omega,(A++B).map (cancel h g),by rw [List.length_map,List.length_append]; omega,?_⟩
  intro p w path
  obtain ⟨lift,eq⟩ := Restrict.closed s v h T path
  obtain ⟨k,ne,gen⟩ := span _ _ lift
  have e : cancel h g (scale k (wordEffect w)) = scale (dot h g * k) (wordEffect w) := by
    have mul : dot h (scale k (wordEffect w)) = k * dot h (wordEffect w) :=
      (Eliminate.functional h).mul k _
    rw [eq,Int.mul_zero] at mul
    funext j
    simp only [cancel,mul,scale,Int.zero_mul,Int.sub_zero,Int.mul_assoc]
  exact ⟨_,Int.mul_ne_zero nz ne,e ▸ reduce_span (h := h) gen⟩

end AckermannBVASS.Dimension
