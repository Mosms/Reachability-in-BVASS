import Std

namespace Planar.Paths.Height

abbrev Graph (Q : Type) := Q → Int → Q → Prop

/-- An indexed walk includes its endpoints and checks the counter at every position. -/
structure Walk (G : Graph Q) (n : Nat) where
  state : Nat → Q
  value : Nat → Int
  legal : ∀ i, i ≤ n → 0 ≤ value i
  step : ∀ i, i < n → G (state i) (value (i+1) - value i) (state (i+1))

def Walk.slice (w : Walk G n) (l r : Nat) (lr : l ≤ r) (rn : r ≤ n) :
    Walk G (r-l) where
  state i := w.state (l+i)
  value i := w.value (l+i)
  legal i hi := w.legal _ (by omega)
  step i hi := w.step _ (by omega)

def Walk.translate (w : Walk G n) (d : Int) (guard : ∀ i, i ≤ n → 0 ≤ w.value i + d) :
    Walk G n where
  state := w.state
  value i := w.value i + d
  legal := guard
  step i hi := by
    rw [show w.value (i+1) + d - (w.value i+d) = w.value (i+1)-w.value i by omega]
    exact w.step i hi

def Walk.join (u : Walk G n) (v : Walk G m) (s : u.state n = v.state 0)
    (x : u.value n = v.value 0) : Walk G (n+m) where
  state i := if i < n then u.state i else v.state (i-n)
  value i := if i < n then u.value i else v.value (i-n)
  legal i hi := by split <;> first | exact u.legal _ (by omega) | exact v.legal _ (by omega)
  step i hi := by
    by_cases h : i+1 < n
    · simp [h,show i<n by omega,u.step i (by omega)]
    · by_cases j : i < n
      · have e : i+1 = n := by omega
        simpa [j,e,← s,← x] using (show G (u.state i) (u.value (i+1)-u.value i)
          (u.state (i+1)) from u.step i j)
      · simp [j,h,show i+1-n=i-n+1 by omega,v.step (i-n) (by omega)]

theorem Walk.join_start (u : Walk G n) (v : Walk G m) (s x) :
    (u.join v s x).state 0 = u.state 0 ∧ (u.join v s x).value 0 = u.value 0 := by
  cases n <;> simp_all [Walk.join]

theorem Walk.join_end (u : Walk G n) (v : Walk G m) (s x) :
    (u.join v s x).state (n+m) = v.state m ∧ (u.join v s x).value (n+m) = v.value m := by
  simp [Walk.join,show ¬ n+m<n by omega]

def Shortest (w : Walk G n) : Prop := ∀ m (v : Walk G m),
  v.state 0 = w.state 0 → v.value 0 = w.value 0 →
  v.state m = w.state n → v.value m = w.value n → n ≤ m

/-- The two outer marked configurations match the two inner marked configurations after one
translation. This cuts two nonempty excursions from any shortest walk. -/
theorem surgery (w : Walk G n) (short : Shortest w) {l L R r : Nat}
    (h₁ : l ≤ L) (h₂ : L ≤ R) (h₃ : R ≤ r) (h₄ : r ≤ n)
    (sl : w.state l = w.state L) (sr : w.state R = w.state r)
    (d : Int) (xl : w.value l = w.value L+d) (xr : w.value r = w.value R+d)
    (guard : ∀ i, L ≤ i → i ≤ R → 0 ≤ w.value i + d) :
    l = L ∧ R = r := by
  let a := w.slice 0 l (by omega) (by omega)
  let b := (w.slice L R h₂ (by omega)).translate d (by
    intro i hi; exact guard (L+i) (by omega) (by omega))
  let c := w.slice r n h₄ (by omega)
  have join₁ : a.state (l-0) = b.state 0 := by simpa [a,b,Walk.slice,Walk.translate] using sl
  have join₂ : a.value (l-0) = b.value 0 := by simpa [a,b,Walk.slice,Walk.translate] using xl
  let ab := a.join b join₁ join₂
  have p := Walk.join_start a b join₁ join₂
  have q := Walk.join_end a b join₁ join₂
  have er : L+(R-L)=R := by omega
  have z : r+(n-r)=n := by omega
  have eq₁ : ab.state ((l-0)+(R-L)) = c.state 0 := by
    change (a.join b join₁ join₂).state _ = _
    rw [q.1]; simpa [b,c,Walk.translate,Walk.slice,er] using sr
  have eq₂ : ab.value ((l-0)+(R-L)) = c.value 0 := by
    change (a.join b join₁ join₂).value _ = _
    rw [q.2]; simpa [b,c,Walk.translate,Walk.slice,er] using xr.symm
  let v := ab.join c eq₁ eq₂
  have i := Walk.join_start ab c eq₁ eq₂
  have j := Walk.join_end ab c eq₁ eq₂
  have small := short _ v (i.1.trans p.1) (i.2.trans p.2)
    (j.1.trans (by simp [c,Walk.slice,z])) (j.2.trans (by simp [c,Walk.slice,z]))
  omega

theorem last_true (P : Nat → Prop) (N : Nat) (h : ∃ i, i ≤ N ∧ P i) :
    ∃ i, i ≤ N ∧ P i ∧ ∀ j, i < j → j ≤ N → ¬P j := by
  induction N with
  | zero => obtain ⟨i,hi,h⟩ := h; exact ⟨i,hi,h,by omega⟩
  | succ N ih =>
    by_cases endp : P (N+1)
    · exact ⟨N+1,by omega,endp,by omega⟩
    · have small : ∃ i, i ≤ N ∧ P i := by
        obtain ⟨i,hi,p⟩ := h
        have ne : i ≠ N+1 := fun e => endp (e ▸ p)
        exact ⟨i,by omega,p⟩
      obtain ⟨i,hi,p,hh⟩ := ih small
      refine ⟨i,by omega,p,?_⟩
      intro j ij jN
      by_cases e : j=N+1
      · simpa [e] using endp
      · exact hh j ij (by omega)

theorem first_true (P : Nat → Prop) {N : Nat} (h : P N) :
    ∃ i, i ≤ N ∧ P i ∧ ∀ j, j < i → ¬P j := by
  have hh : ∃ j, j ≤ N ∧ P (N-j) := ⟨0,by omega,by simpa using h⟩
  obtain ⟨j,hj,p,last⟩ := last_true (fun k => P (N-k)) N hh
  refine ⟨N-j,by omega,p,?_⟩
  intro i hi
  have := last (N-i) (by omega) (by omega)
  simpa [show N-(N-i)=i by omega] using this

/-- Nearest crossings of a height level, on either side of an indexed peak. -/
structure Mark (f : Nat → Int) (n k : Nat) (h : Int) where
  left : Nat
  right : Nat
  bounds : left ≤ k ∧ k ≤ right ∧ right ≤ n
  inside : ∀ i, left ≤ i → i ≤ right → h ≤ f i
  earlier : 0 < left ∧ f (left-1) < h
  later : right < n ∧ f (right+1) < h

theorem crossing (f : Nat → Int) (kn : k ≤ n) (start : f 0 < h) (endp : f n < h)
    (top : h ≤ f k) : Nonempty (Mark f n k h) := by
  obtain ⟨i,ik,low,ilast⟩ := last_true (fun j => f j < h) k ⟨0,by omega,start⟩
  obtain ⟨j,jn,low',jfirst⟩ := first_true (fun t => f (k+t) < h)
    (N:=n-k) (by simpa [show k+(n-k)=n by omega] using endp)
  have ni : i ≠ k := by intro e; subst i; omega
  have nj : j ≠ 0 := by intro e; subst j; simp at low'; omega
  have i₁ : i < k := by omega
  have j₁ : 0 < j := by omega
  refine ⟨⟨i+1,k+j-1,⟨by omega,by omega,by omega⟩,?_,⟨by omega,by simpa using low⟩,?_⟩⟩
  · intro t lt tr
    by_cases tk : t ≤ k
    · have := ilast t (by omega) tk
      omega
    · have := jfirst (t-k) (by omega)
      simp only [show k+(t-k)=t by omega] at this
      omega
  · exact ⟨by omega,by simpa [show k+j-1+1=k+j by omega] using low'⟩

theorem Mark.nested (lo : Mark f n k h) (hi : Mark f n k H) (order : h ≤ H) :
    lo.left ≤ hi.left ∧ hi.right ≤ lo.right := by
  obtain ⟨ll,lr,lb,lin,learly,llate⟩ := lo
  obtain ⟨hl,hr,hb,hin,hearly,hlate⟩ := hi
  simp only
  constructor
  · by_cases e : ll ≤ hl
    · exact e
    · have := hin (ll-1) (by omega) (by omega); omega
  · by_cases e : hr ≤ lr
    · exact e
    · have := hin (lr+1) (by omega) (by omega); omega

def cart (xs : List A) (ys : List B) : List (A × B) :=
  xs.flatMap fun x => ys.map (x,·)

theorem length_cart (xs : List A) (ys : List B) :
    (cart xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cart]
  | cons x xs ih => simpa [cart,Nat.add_mul,Nat.add_comm] using congrArg (ys.length+·) ih

theorem mem_cart {x : A} {y : B} (hx : x ∈ xs) (hy : y ∈ ys) : (x,y) ∈ cart xs ys :=
  List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem finite_count {K : Nat} (f : Fin K → A) (all : List A)
    (contains : ∀ i, f i ∈ all) (inj : ∀ i j, f i = f j → i = j) : K ≤ all.length := by
  have nd : ((List.finRange K).map f).Nodup :=
    List.pairwise_map.mpr ((List.nodup_finRange K).imp fun h e => h (inj _ _ e))
  have h := nd.length_le_of_subset (l₂:=all) (by
    intro a ha; obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha; exact contains i)
  simpa using h

def Signed (pos : Bool) (w : Walk G n) (i : Nat) : Int :=
  if pos then w.value i else -w.value i

abbrev Record (N W : Nat) := (Fin N × Fin N) × (Fin W × Fin W)

def Mark.record {G : Graph (Fin N)} (w : Walk G n) (m : Mark f n k h)
    (W : Nat) (step : ∀ i, i<n → -(W:Int) ≤ f (i+1)-f i ∧ f (i+1)-f i ≤ W) :
    Record N W := by
  let l := m.left
  let r := m.right
  have bl := m.bounds
  have le := m.earlier
  have ri := m.later
  have leftBound := (step (m.left-1) (by omega)).2
  have rightBound := (step m.right (by omega)).1
  have leftLower := m.inside m.left (by omega) (by omega)
  have rightLower := m.inside m.right (by omega) (by omega)
  have eql : m.left - 1 + 1 = m.left := by omega
  rw [eql] at leftBound
  exact ((w.state l,w.state r),
    (⟨(f l-h).toNat,by dsimp [l]; omega⟩,⟨(f r-h).toNat,by dsimp [r]; omega⟩))

private theorem distinct_records {G : Graph (Fin N)} (w : Walk G n) (short : Shortest w)
    (pos : Bool) {k : Nat} {h H : Int} (lo : Mark (Signed pos w) n k h)
    (hi : Mark (Signed pos w) n k H) (order : h < H) (above : Signed pos w 0 < h) (W : Nat)
    (step : ∀ i, i<n → -(W:Int) ≤ Signed pos w (i+1)-Signed pos w i ∧
      Signed pos w (i+1)-Signed pos w i ≤ W) :
    lo.record w W step ≠ hi.record w W step := by
  intro eq
  have sl := congrArg (fun p : Record _ _ => p.1.1) eq
  have sr := congrArg (fun p : Record _ _ => p.1.2) eq
  have xl := congrArg (fun p : Record _ _ => p.2.1.val) eq
  have xr := congrArg (fun p : Record _ _ => p.2.2.val) eq
  simp only [Mark.record] at sl sr xl xr
  have lb := lo.bounds
  have hb := hi.bounds
  have ll := lo.inside lo.left (by omega) (by omega)
  have lr := lo.inside lo.right (by omega) (by omega)
  have hl := hi.inside hi.left (by omega) (by omega)
  have hr := hi.inside hi.right (by omega) (by omega)
  have nest := lo.nested hi (Int.le_of_lt order)
  cases pos with
  | true =>
    simp only [Signed, ite_true] at xl xr ll lr hl hr above
    have fund := w.legal 0 (by omega)
    have s := surgery w short nest.1 (by omega) nest.2 lb.2.2 sl sr.symm
      (h-H) (by omega) (by omega) (by
        intro i Li iR; have inside := hi.inside i Li iR
        change H ≤ w.value i at inside; omega)
    rw [s.1] at xl ll
    omega
  | false =>
    simp only [Signed, Bool.false_eq_true, ite_false] at xl xr ll lr hl hr above
    have s := surgery w short nest.1 (by omega) nest.2 lb.2.2 sl sr.symm
      (H-h) (by omega) (by omega) (by
        intro i _ iR; have fund := w.legal i (by omega); omega)
    rw [s.1] at xl ll
    omega

/-- A shortest one-counter path has neither a peak nor a valley farther than
`N²W²` from the interval between its two endpoints. -/
theorem shortest_height {G : Graph (Fin N)} (w : Walk G n) (short : Shortest w) (W : Nat)
    (bound : ∀ p d q, G p d q → -(W:Int) ≤ d ∧ d ≤ W)
    {k : Nat} (kn : k ≤ n) (pos : Bool) :
    Signed pos w k ≤ max (Signed pos w 0) (Signed pos w n) + ((N*N)*(W*W) : Nat) := by
  classical
  let base := max (Signed pos w 0) (Signed pos w n)
  let K := (N*N)*(W*W)
  change Signed pos w k ≤ base + (K : Int)
  by_cases ok : Signed pos w k ≤ base + (K : Int)
  · exact ok
  · have move (i : Nat) (hi : i<n) := bound _ _ _ (w.step i hi)
    have step (i : Nat) (hi : i<n) : -(W:Int) ≤ Signed pos w (i+1)-Signed pos w i ∧
        Signed pos w (i+1)-Signed pos w i ≤ W := by
      have := move i hi; cases pos <;> simp [Signed] <;> omega
    have b₀ : Signed pos w 0 ≤ base := Int.le_max_left ..
    have bn : Signed pos w n ≤ base := Int.le_max_right ..
    let level (i : Fin (K+1)) := base+(i.val:Int)+1
    let mark (i : Fin (K+1)) : Mark (Signed pos w) n k (level i) :=
      Classical.choice (crossing _ kn (by dsimp [level]; omega) (by dsimp [level]; omega)
        (by have hi := i.isLt; dsimp [level]; omega))
    let code (i : Fin (K+1)) := (mark i).record w W step
    have neq {i j : Fin (K+1)} (lt : i.val<j.val) : code i ≠ code j :=
      distinct_records w short pos (mark i) (mark j) (by dsimp [level]; omega)
        (by dsimp [level]; omega) W step
    have inj (i j : Fin (K+1)) (e : code i = code j) : i=j := by
      apply Fin.ext
      by_cases a : i.val < j.val
      · exact False.elim (neq a e)
      · by_cases b : j.val < i.val
        · exact False.elim (neq b e.symm)
        · omega
    let all := cart (cart (List.finRange N) (List.finRange N)) (cart (List.finRange W) (List.finRange W))
    have card := finite_count code all (fun i =>
      mem_cart (mem_cart (by simp) (by simp)) (mem_cart (by simp) (by simp))) inj
    simp only [all, length_cart, List.length_finRange] at card
    dsimp [K] at card; omega

def SameEnds (u : Walk G n) (v : Walk G m) : Prop :=
  v.state 0 = u.state 0 ∧ v.value 0 = u.value 0 ∧ v.state m = u.state n ∧ v.value m = u.value n

theorem shortest_exists (w : Walk G n) : ∃ (m : Nat) (v : Walk G m), SameEnds w v ∧ Shortest v := by
  let P (k : Nat) := ∃ v : Walk G k, SameEnds w v
  have hp : P n := ⟨w,rfl,rfl,rfl,rfl⟩
  obtain ⟨m,_,⟨v,a,b,c,d⟩,lower⟩ := first_true P hp
  refine ⟨m,v,⟨a,b,c,d⟩,?_⟩
  intro k u a' b' c' d'
  by_cases h : m ≤ k
  · exact h
  · exact False.elim (lower k (by omega) ⟨u,a'.trans a,b'.trans b,c'.trans c,d'.trans d⟩)

theorem shortest_norepeat (w : Walk G n) (short : Shortest w) {i j : Nat}
    (ij : i ≤ j) (jn : j ≤ n) (st : w.state i = w.state j) (eq : w.value i = w.value j) : i=j :=
  (surgery w short ij (Nat.le_refl j) (Nat.le_refl j) jn st rfl 0
    (by simpa using eq) (by simp) (by intro h _ ub; simpa using w.legal h (by omega))).1

/-- For nearby endpoint counters there is an unstarred word of the numerical
length claimed in the scalar appendix. The absolute start counter is unrestricted. -/
theorem nearby {G : Graph (Fin N)} (w : Walk G n) (W C : Nat)
    (bound : ∀ p d q, G p d q → -(W:Int) ≤ d ∧ d ≤ W)
    (delta : (w.value n - w.value 0).natAbs ≤ C) :
    ∃ (m : Nat) (v : Walk G m), SameEnds w v ∧ m ≤ N*(C+2*((N*N)*(W*W))+1) := by
  obtain ⟨m,v,ends,short⟩ := shortest_exists w
  let H := (N*N)*(W*W)
  let K := C+2*H+1
  let base := min (v.value 0) (v.value m) - (H : Int)
  have bounds (i : Fin (m+1)) : base ≤ v.value i.val ∧ v.value i.val < base + (K : Int) := by
    have lo := shortest_height v short W bound (k:=i.val) (by have := i.isLt; omega) false
    have hi := shortest_height v short W bound (k:=i.val) (by have := i.isLt; omega) true
    simp only [Signed, ite_true, Bool.false_eq_true, ite_false] at lo hi
    have d' : (v.value m-v.value 0).natAbs ≤ C := by rwa [ends.2.2.2,ends.2.1]
    have d₁ := Int.le_natAbs (a:=v.value m-v.value 0)
    have d₂ := Int.le_natAbs (a:=-(v.value m-v.value 0))
    rw [Int.natAbs_neg] at d₂
    change -(v.value i.val) ≤ max (-(v.value 0)) (-(v.value m)) + (H:Int) at lo
    change v.value i.val ≤ max (v.value 0) (v.value m) + (H:Int) at hi
    have kk : (K : Int) = (C : Int)+2*(H:Int)+1 := by simp [K]
    change min (v.value 0) (v.value m) - (H:Int) ≤ v.value i.val ∧
      v.value i.val < min (v.value 0) (v.value m)-(H:Int)+(K:Int)
    rw [kk]
    omega
  let code (i : Fin (m+1)) : Fin N × Fin K :=
    (v.state i.val, ⟨(v.value i.val-base).toNat,by have := bounds i; omega⟩)
  have inject (i j : Fin (m+1)) (eq : code i = code j) : i=j := by
    have st := congrArg Prod.fst eq
    have z := congrArg (fun x : Fin N × Fin K => x.2.val) eq
    change v.state i.val = v.state j.val at st
    change (v.value i.val-base).toNat = (v.value j.val-base).toNat at z
    have hb := bounds i
    have hb' := bounds j
    have xx : v.value i.val = v.value j.val := by omega
    apply Fin.ext
    by_cases order : i.val ≤ j.val
    · exact shortest_norepeat v short order (by have := j.isLt; omega) st xx
    · exact (shortest_norepeat v short (by omega) (by have := i.isLt; omega) st.symm xx.symm).symm
  have count := finite_count code (cart (List.finRange N) (List.finRange K))
    (fun _ => mem_cart (by simp) (by simp)) inject
  simp only [length_cart,List.length_finRange] at count
  exact ⟨m,v,ends,Nat.le_trans (by omega : m ≤ m+1) count⟩

end Planar.Paths.Height
