import PathInduction

namespace AckermannBVASS.Joint
open Dimension Eliminate

theorem ambient (V : OrdinaryVASS d) : Rank V d := by
  let L := (List.finRange d).map (fun i => unitCoeff i 1)
  have aux (J : List (Fin d)) (x : Effect d) (zero : ∀ i, i ∉ J → x i = 0) : Span L x := by
    induction J generalizing x with
    | nil =>
      rw [show x = fun _ => 0 from funext fun i => zero i (by simp)]
      exact .zero
    | cons i J ih =>
      let y : Effect d := fun j => if j = i then 0 else x j
      have eq : x = addEffect y (scale (x i) (unitCoeff i 1)) := by
        funext j
        by_cases e : j = i <;> simp [addEffect,y,scale,unitCoeff,e]
      rw [eq]
      refine .add (ih y ?_) (.mul _ (.unit (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)))
      intro j hj
      by_cases e : j = i
      · simp [y,e]
      simp [y,e,zero j (by simp [e,hj])]
  exact ⟨L,by simp [L],fun p w _ => ⟨1,by decide,aux (List.finRange d) _ (by simp)⟩⟩


theorem grade_eq (h x : Effect d) : grade h x = dot h x := by
  rw [swap h]; rfl

theorem drop {V : OrdinaryVASS d} (ok : Rank V r) (sep : Separator id V.generators h) (S : Nat) :
    0 < r ∧ Rank (V.gradeTagged h S) (r-1) := by
  obtain ⟨L,len,span⟩ := ok
  have ex : ∃ g ∈ L, dot h g ≠ 0 := by
    apply Classical.byContradiction
    intro no
    apply ((criterion ..).mp sep).2.2
    intro i
    let c := V.shortCycles.get i
    have path := ((V.shortCycles_correct c.1 c.2).mp (List.get_mem ..)).2
    obtain ⟨k,ne,s⟩ := span _ _ path
    have z := annihilate (h := h) (fun g hg =>
      Classical.byContradiction fun ng => no ⟨g,hg,ng⟩) s
    have mul : dot h (scale k (wordEffect c.2)) = k * dot h (wordEffect c.2) :=
      (functional h).mul k _
    exact (Int.mul_eq_zero.mp (mul.symm.trans z)).resolve_left ne
  obtain ⟨g,mem,nz⟩ := ex
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  simp only [List.length_append,List.length_cons] at len
  refine ⟨by omega,(A++B).map (cancel h g),by rw [List.length_map,List.length_append]; omega,?_⟩
  intro p w path
  obtain ⟨lift,eq⟩ := V.gradeTagged_closed h S p path
  rw [grade_eq] at eq
  obtain ⟨k,ne,gen⟩ := span _ _ lift
  have e : cancel h g (scale k (wordEffect w)) = scale (dot h g * k) (wordEffect w) := by
    have mul : dot h (scale k (wordEffect w)) = k * dot h (wordEffect w) :=
      (functional h).mul k _
    rw [eq,Int.mul_zero] at mul
    funext j
    simp only [cancel,mul,scale,Int.zero_mul,Int.sub_zero,Int.mul_assoc]
  exact ⟨_,Int.mul_ne_zero nz ne,e ▸ reduce_span (h := h) gen⟩

def atom (V : OrdinaryVASS d) {r} (h : Rank V r) (p q : Fin V.states) (i j : Fin d → Fin n) :
    Atom n := ⟨⟨d,V,p,q,i,j⟩,r,h⟩

def Strong (V : OrdinaryVASS d) := ∀ p q, ∃ w, EffectWalk V.edge p q w

theorem holds (V : OrdinaryVASS d) (h : Rank V r) (p q : Fin V.states) (i j : Fin d → Fin n)
    (x : Vec n) : (atom V h p q i j).test.holds x ↔ Path V.graph p (project i x) q (project j x) :=
  Iff.rfl

end AckermannBVASS.Joint
