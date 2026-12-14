import Planar.Paths.Pump

namespace Planar.Paths.Residue
open Height Control

def residue (d : Nat) (hd : 0<d) (x : Int) : Fin d :=
  ⟨(x%(d:Int)).toNat,by
    have h := Int.emod_nonneg x (show (d:Int)≠0 by omega)
    have u := Int.emod_lt_of_pos x (show 0<(d:Int) by omega)
    omega⟩

theorem residue_val (d : Nat) (hd : 0<d) (x : Int) :
    ((residue d hd x).val : Int) = x%(d:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

def product (G : Graph Q) (d : Nat) : Graph (Q × Fin d) :=
  fun p a q => G p.1 a q.1 ∧ ((p.2.val:Int)+a)%(d:Int) = (q.2.val:Int)

theorem tracks {G : Graph Q} {d : Nat} {p q : Q × Fin d} (t : Trail (product G d) p q) :
    ((p.2.val : Int)+t.word.sum)%(d:Int) = (q.2.val:Int) := by
  induction t with
  | @nil p =>
    have := p.2.isLt
    simp [Trail.word,Int.emod_eq_of_lt (show 0 ≤ (p.2.val:Int) by omega)
      (show (p.2.val:Int)<(d:Int) by omega)]
  | @cons p r q a edge t ih =>
    change ((p.2.val:Int)+(a+t.word.sum))%_ = _
    rw [← Int.add_assoc, ← Int.emod_add_emod, edge.2, ih]

theorem short {G : Graph (Fin N)} (w : Walk G n) (d : Nat) (hd : 0<d) :
    ∃ t : Trail G (w.state 0) (w.state n), t.word.length ≤ N*d ∧
      (w.value 0+t.word.sum)%(d:Int) = w.value n%(d:Int) := by
  let v : Walk (product G d) n := {
    state := fun i => (w.state i,residue d hd (w.value i))
    value := w.value
    legal := w.legal
    step := by
      intro i hi
      refine ⟨w.step i hi,?_⟩
      rw [residue_val,residue_val,Int.emod_add_emod,
        show w.value i+(w.value (i+1)-w.value i)=w.value (i+1) by omega] }
  obtain ⟨t,len⟩ := (allLabels v).short (cart (List.finRange N) (List.finRange d))
    (fun _ => mem_cart (by simp) (by simp))
  let s := t.map Prod.fst (fun _ _ _ h => h.1)
  refine ⟨s,?_,?_⟩
  · have h : t.word.length<N*d := by simpa [length_cart] using len
    simpa [s,Trail.map_word] using Nat.le_of_lt h
  · have h := tracks t
    change (((residue d hd (w.value 0)).val:Int)+t.word.sum)%(d:Int) = ((residue d hd (w.value n)).val:Int) at h
    simpa [s,Trail.map_word,residue_val,Int.emod_add_emod] using h

abbrev localLength (N W P : Nat) := N*(P*W+W+2*((N*N)*(W*W))+1)

private theorem low {G : Graph (Fin N)} (w : Walk G n) (W K : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W)
    (start : w.value 0 ≤ (K:Int)) (last : w.value n ≤ (K:Int)) :
    ∃ t : Trail G (w.state 0) (w.state n), t.word.length ≤ N*(K+2*((N*N)*(W*W))+1) ∧
      Legal (w.value 0) t.word ∧ w.value 0+t.word.sum=w.value n := by
  have a := w.legal 0 (by omega)
  have b := w.legal n (by omega)
  have delta : (w.value n-w.value 0).natAbs≤K := by
    have hx : -((K:Int))≤w.value n-w.value 0 ∧ w.value n-w.value 0≤K := by omega
    generalize w.value n-w.value 0 = x at hx ⊢
    cases x <;> simp_all <;> omega
  obtain ⟨m,v,ends,len⟩ := nearby w W K bd delta
  have h := allLabels_spec v
  let t := (allLabels v).retarget ends.1 ends.2.2.1
  refine ⟨t,?_,?_,?_⟩
  · simpa [t,h.1] using len
  · simpa [t,ends.2.1] using h.2.2
  · simpa [t,ends.2.1,ends.2.2.2] using h.2.1

theorem prefix_path {G : Graph (Fin N)} (w : Walk G n) (W P d : Nat) (hd : 0<d)
    (size : N*d≤P) (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W) :
    ∃ t : Trail G (w.state 0) (w.state n), t.word.length ≤ localLength N W P + P ∧
      Legal (w.value 0) t.word ∧ (w.value 0+t.word.sum)%(d:Int) = w.value n%(d:Int) := by
  let H := P*W
  have high {m : Nat} (v : Walk G m) (fund : (H:Int) ≤ v.value 0) :
      ∃ t : Trail G (v.state 0) (v.state m), t.word.length≤P ∧
        Legal (v.value 0) t.word ∧ (v.value 0+t.word.sum)%(d:Int)=v.value m%(d:Int) := by
    obtain ⟨s,len,mod⟩ := short v d hd
    have ms := mass_bound s.word W (s.bounded W bd)
    have hP := Nat.le_trans len size
    have cap : mass s.word ≤ H := Nat.le_trans ms (Nat.mul_le_mul_right W hP)
    exact ⟨s,hP,legal_mass _ (by omega),mod⟩
  by_cases hs : (H:Int) ≤ w.value 0
  · obtain ⟨t,l,a,e⟩ := high w hs
    exact ⟨t,by omega,a,e⟩
  · by_cases he : w.value n ≤ (H+W : Nat)
    · obtain ⟨t,l,a,e⟩ := low w W (H+W) bd (by omega) he
      exact ⟨t,by change _ ≤ N*(H+W+2*((N*N)*(W*W))+1)+P; omega,a,by rw [e]⟩
    · have pass : (H:Int) ≤ w.value n := by omega
      obtain ⟨i,hi,hv,first⟩ := first_true (fun k => (H:Int) ≤ w.value k) pass
      have nonzero : i≠0 := fun e => hs (e ▸ hv)
      have before := first (i-1) (by omega)
      have mov := (bd _ _ _ (w.step (i-1) (by omega))).2
      rw [show i-1+1=i by omega] at mov
      have top : w.value i ≤ (H+W : Nat) := by omega
      let a := w.slice 0 i (by omega) hi
      let b := w.slice i n hi (by omega)
      obtain ⟨u,ul,ug,ue⟩ := low a W (H+W) bd (by change w.value 0 ≤ _; omega)
        (by simpa [a,Walk.slice] using top)
      obtain ⟨v,vl,vg,ve⟩ := high b (by simpa [b,Walk.slice] using hv)
      have seam : a.state (i-0)=b.state 0 := by simp [a,b,Walk.slice]
      have z : i+(n-i)=n := by omega
      let t := (u.append (v.retarget seam.symm (by change w.state (i+(n-i)) = w.state n; rw [z]))).retarget
        (show a.state 0 = w.state 0 from rfl) rfl
      have tw : t.word=u.word++v.word := by simp [t,Trail.append_word]
      have ue' : w.value 0+u.word.sum = w.value i := by simpa [a,Walk.slice] using ue
      refine ⟨t,?_,?_,?_⟩
      · rw [tw,List.length_append]; dsimp [localLength]; dsimp [H] at ul; omega
      · rw [tw,legal_append,ue']; exact ⟨ug,by simpa [b,Walk.slice] using vg⟩
      · rw [tw,List.sum_append,← Int.add_assoc,ue']
        simpa [b,Walk.slice,z] using ve

end Planar.Paths.Residue
