import StoreWalk
namespace AckermannBVASS.Dimension
open Rows Rank Residue Restrict Trees Relations
open Eliminate (dot)
variable {T : Table D d q} {h : Effect d}

theorem hyperplane {U : Table D d l}
    (witness : ∃ p w, EffectWalk (Tail.edge T) p p w ∧ dot h (wordEffect w) ≠ 0)
    (bound : Bound T r) (s : Fin l → Fin q)
    (lifted : ∀ p w, EffectWalk (Tail.edge U) p p w →
      EffectWalk (Tail.edge T) (s p) (s p) w ∧ dot h (wordEffect w) = 0) :
    0 < r ∧ Bound U (r-1) := by
  obtain ⟨L,len,span⟩ := bound
  have ex : ∃ g ∈ L, dot h g ≠ 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨_,w,walk,nz⟩ := witness
    obtain ⟨k,ne,s⟩ := span _ _ walk
    have zero := annihilate (h := h) (fun g hg =>
      Classical.byContradiction fun ng => no ⟨g,hg,ng⟩) s
    have mul : dot h (scale k (wordEffect w)) = k * dot h (wordEffect w) :=
      (Eliminate.functional h).mul k _
    exact Int.mul_ne_zero ne nz (mul.symm.trans zero)
  obtain ⟨g,mem,nz⟩ := ex
  obtain ⟨A,B,rfl⟩ := List.append_of_mem mem
  simp only [List.length_append,List.length_cons] at len
  refine ⟨by omega,(A++B).map (cancel h g),by rw [List.length_map,List.length_append]; omega,?_⟩
  intro p w path
  obtain ⟨lift,eq⟩ := lifted _ _ path
  obtain ⟨k,ne,gen⟩ := span _ _ lift
  have e : cancel h g (scale k (wordEffect w)) = scale (dot h g * k) (wordEffect w) := by
    have mul : dot h (scale k (wordEffect w)) = k * dot h (wordEffect w) :=
      (Eliminate.functional h).mul k _
    rw [eq,Int.mul_zero] at mul
    funext j
    simp only [cancel,mul,scale,Int.zero_mul,Int.sub_zero,Int.mul_assoc]
  exact ⟨_,Int.mul_ne_zero nz ne,e ▸ reduce_span (h := h) gen⟩


theorem visible (strong : Strong T) (s : side T p)
    (hx : Cofinal (system T) p) (i : Fin d) :
    ∃ p w, EffectWalk (Tail.edge T) p p w ∧ dot (unitCoeff i 1) (wordEffect w) ≠ 0 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨u,v,a,e⟩ := s
  obtain ⟨w,path⟩ := strong v u
  obtain ⟨x,hx',_⟩ := hx (zero _)
  obtain ⟨y,hy,hi⟩ := hx (fun j => x j + 1)
  have eq (t) (ht : Reach (system T) p t) :
      (a i + (t i : Int)) + wordEffect w i = 0 := by
    have step : Tail.edge T u v (addEffect a (intVec t)) :=
      .inr ⟨p,a,t,e,.start (.inl ht),rfl⟩
    have h : dot (unitCoeff i 1) (wordEffect (addEffect a (intVec t)::w)) = 0 :=
      Classical.byContradiction fun ne => no ⟨u,_,.cons step path,ne⟩
    rw [Eliminate.dot_unit,Int.one_mul,wordEffect_cons] at h
    exact h
  have := eq x hx'
  have := eq y hy
  have g : x i + 1 ≤ y i := hi i
  omega

theorem stored {K : Fin m → Store.Key q n} {E : Sets D d q}
    {allow : Fin q → Vec n → Prop} (sel : Fin n → Fin d) (j : Fin n)
    (strong : Strong T) (s : side T p) (hx : Cofinal (system T) p)
    (ok : Store.Legal K allow)
    (safe : ∀ p x, Store.stop E p x → Reach (system T) p x)
    (bound : Bound T r) : 0 < r ∧ Bound (Store.table K E sel T) (r-1) := by
  refine hyperplane (visible strong s hx (sel j)) bound (fun i => (K i).state) ?_
  intro i w path
  obtain ⟨lift,g⟩ := Store.closed ok safe path
  exact ⟨lift,by rw [Eliminate.dot_unit,Int.one_mul,g]⟩
end AckermannBVASS.Dimension
