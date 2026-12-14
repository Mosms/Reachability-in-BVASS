import Planar.Paths.Control

namespace Planar.Paths.Pump
open Height Control

variable {Q : Type} {G : Graph Q}

theorem displacement (w : Walk G n) (W : Nat) (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W)
    {i : Nat} (hi : i≤n) : w.value i - w.value 0 ≤ (i*W : Nat) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h := ih (by omega)
    have s := (bd _ _ _ (w.step i (by omega))).2
    rw [Nat.succ_mul,Int.natCast_add]
    omega

def Seen (w : Walk G n) (q : Q) : Prop := ∃ i, i≤n ∧ w.state i = q

/-- Deleting a nonpositive loop and moving the suffix up preserves every guard. -/
theorem erase_nonpos (w : Walk G n) {i j : Nat} (ij : i<j) (jn : j≤n)
    (st : w.state i=w.state j) (vj : w.value j ≤ w.value i) :
    ∃ (m : Nat) (v : Walk G m), m<n ∧ v.value 0=w.value 0 ∧ w.value n ≤ v.value m ∧
      ∀ p, Seen v p → Seen w p := by
  let a := w.slice 0 i (by omega) (by omega)
  let b := (w.slice j n jn (by omega)).translate (w.value i-w.value j) (by
    intro h le; have := w.legal (j+h) (by omega); change 0 ≤ w.value (j+h)+_; omega)
  have hs : a.state (i-0) = b.state 0 := by simpa [a,b,Walk.slice,Walk.translate] using st
  have hx : a.value (i-0) = b.value 0 := by simp [a,b,Walk.slice,Walk.translate]; omega
  let v := a.join b hs hx
  have start := (Walk.join_start a b hs hx).2
  have endp := (Walk.join_end a b hs hx).2
  refine ⟨_,v,by omega,start,?_,?_⟩
  · change w.value n ≤ (a.join b hs hx).value _
    rw [endp]
    change w.value n ≤ w.value (j+(n-j))+_
    rw [show j+(n-j)=n by omega]; omega
  · rintro p ⟨t,ht,rfl⟩
    change ∃ k, k≤n ∧ w.state k = if t < i-0 then a.state t else b.state (t-(i-0))
    split <;> first | exact ⟨0+t,by omega,rfl⟩ | exact ⟨j+(t-(i-0)),by omega,rfl⟩

theorem repeat_controls (f : Fin (N+1) → Fin N) :
    ∃ i j, i.val < j.val ∧ f i = f j := by
  classical
  by_cases h : ∃ i j, i.val < j.val ∧ f i = f j
  · exact h
  · have inj (i j : Fin (N+1)) (eq : f i = f j) : i=j := by
      apply Fin.ext
      by_cases h₁ : i.val < j.val
      · exact False.elim (h ⟨i,j,h₁,eq⟩)
      · by_cases h₂ : j.val < i.val
        · exact False.elim (h ⟨j,i,h₂,eq.symm⟩)
        · omega
    have := finite_count f (List.finRange N) (by simp) inj
    simp at this
    omega

private theorem minimum (f : Nat → Int) (l k : Nat) :
    ∃ b, l≤b ∧ b≤l+k ∧ ∀ i, l≤i → i≤l+k → f b≤ f i := by
  induction k with
  | zero =>
    refine ⟨l,by omega,by omega,?_⟩
    intro i h h'
    have eq : i=l := by omega
    simp [eq]
  | succ k ih =>
    obtain ⟨b,lb,ub,min⟩ := ih
    by_cases h : f b ≤ f (l+k+1)
    · refine ⟨b,lb,by omega,?_⟩; intro i li hi
      by_cases e : i=l+k+1
      · simpa [e] using h
      · exact min i li (by omega)
    · refine ⟨l+k+1,by omega,by omega,?_⟩; intro i li hi
      by_cases e : i=l+k+1
      · simp [e]
      · have := min i li (by omega); omega

theorem rotate (w : Walk G n) {i j : Nat} (ij : i≤j) (jn : j≤n)
    (st : w.state i=w.state j) (gain : w.value i < w.value j) :
    ∃ (r : Q) (t : Trail G r r), Seen w r ∧ t.word.length=j-i ∧
      0<t.word.sum ∧ Legal 0 t.word := by
  obtain ⟨b,ib,bj,min⟩ := minimum w.value i (j-i)
  rw [show i+(j-i)=j by omega] at bj min
  let a := (w.slice b j bj jn).translate (-w.value b) (by
    intro h le; have := min (b+h) (by omega) (by omega); change 0≤w.value (b+h)+_; omega)
  let c := (w.slice i b ib (by omega)).translate (w.value j-w.value i-w.value b) (by
    intro h le; have := min (i+h) (by omega) (by omega); change 0≤w.value (i+h)+_; omega)
  have hs : a.state (j-b) = c.state 0 := by
    simpa [a,c,Walk.slice,Walk.translate,show b+(j-b)=j by omega] using st.symm
  have hx : a.value (j-b)=c.value 0 := by
    simp [a,c,Walk.slice,Walk.translate,show b+(j-b)=j by omega]; omega
  let v := a.join c hs hx
  have start := Walk.join_start a c hs hx
  have last := Walk.join_end a c hs hx
  have es : v.state 0 = w.state b := by simpa [v,a,Walk.slice,Walk.translate] using start.1
  have ee : v.state ((j-b)+(b-i)) = w.state b := by
    simpa [v,c,Walk.slice,Walk.translate,show i+(b-i)=b by omega] using last.1
  have vs : v.value 0 = 0 := by
    have := start.2; change v.value 0 = w.value (b+0) + -w.value b at this; simp at this; omega
  have ve : v.value ((j-b)+(b-i)) = w.value j-w.value i := by
    have := last.2; change v.value _ = w.value (i+(b-i)) + _ at this
    rw [show i+(b-i)=b by omega] at this; omega
  let t := (allLabels v).retarget es ee
  refine ⟨w.state b,t,⟨b,by omega,rfl⟩,?_⟩
  have h := allLabels_spec v
  rw [vs,ve,Int.zero_add] at h
  simpa [t,show (j-b)+(b-i)=j-i by omega,h.1,h.2.1,h.2.2] using
    (show 0 < w.value j-w.value i by omega)

/-- A sufficiently large gain forces a positive cycle at a control visited by
the given walk. Its cyclic rotation is executable from counter zero. -/
theorem extract {G : Graph (Fin N)} (w : Walk G n) (W : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int) ≤ a ∧ a ≤ W)
    (big : (N*W : Nat) < w.value n-w.value 0) :
    ∃ (r : Fin N) (t : Trail G r r), Seen w r ∧ t.word.length ≤ N ∧
      0<t.word.sum ∧ Legal 0 t.word := by
  let P (k : Nat) := ∃ v : Walk G k, w.value 0=v.value 0 ∧ w.value n≤v.value k ∧
    ∀ p, Seen v p → Seen w p
  have hp : P n := ⟨w,rfl,by omega,fun _ h => h⟩
  obtain ⟨m,_,⟨v,vs,ve,seen⟩,least⟩ := first_true P hp
  have mn : N<m := by
    by_cases h : m≤N
    · have := displacement v W bd (i:=m) (by omega)
      have := Nat.mul_le_mul_right W h
      omega
    · omega
  obtain ⟨i,j,ij,st⟩ := repeat_controls (fun k : Fin (N+1) => v.state k.val)
  have jn : j.val≤m := by have := j.isLt; omega
  have gain : v.value i.val < v.value j.val := by
    by_cases h : v.value j.val ≤ v.value i.val
    · obtain ⟨k,u,km,u₀,uend,drops⟩ := erase_nonpos v ij jn st h
      exact False.elim (least k km ⟨u,vs.trans u₀.symm,Int.le_trans ve uend,
        fun p hh => seen p (drops p hh)⟩)
    · omega
  obtain ⟨r,t,here,len,h,ok⟩ := rotate v (by omega : i.val≤j.val) jn st gain
  exact ⟨r,t,seen r here,by have := j.isLt; omega,h,ok⟩

end Planar.Paths.Pump
