import Planar.Paths.ScalarFlat

namespace Planar.Paths.ScalarFlat
open Height Control

def weights (W : Nat) := (List.range (2*W+1)).map fun (i : Nat) => (i:Int)-(W:Int)

theorem mem_weights {W : Nat} {a : Int} (h : -(W:Int)≤a ∧ a≤W) : a ∈ weights W := by
  apply List.mem_map.mpr
  refine ⟨(a+(W:Int)).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [Int.toNat_of_nonneg (by omega)]; omega

noncomputable def emptyTrails (G : Graph (Fin N)) (p q : Fin N) : List (Trail G p q) :=
  if h : p=q then [(Trail.nil p).retarget rfl h] else []

/-- Enumerate only actual edges. The bounded graph may be specified extensionally. -/
noncomputable def trails (G : Graph (Fin N)) (p q : Fin N) (W : Nat) :
    Nat → List (Trail G p q)
  | 0 => emptyTrails G p q
  | k+1 => by
    classical
    exact emptyTrails G p q ++ (List.finRange N).flatMap (fun r =>
      (weights W).flatMap (fun a => if e : G p a r then
        (trails G r q W k).map (Trail.cons a e) else []))

theorem mem_trails {G : Graph (Fin N)} {W : Nat} (bd : ∀ p a q, G p a q → -(W:Int)≤a ∧ a≤W)
    (t : Trail G p q) (k : Nat) (small : t.word.length ≤ k) : t ∈ trails G p q W k := by
  classical
  induction k generalizing p q with
  | zero =>
    cases t with
    | nil p => simp [trails,emptyTrails,Trail.retarget]
    | cons a e t => simp [Trail.word] at small
  | succ k ih =>
    rw [trails,List.mem_append]
    cases t with
    | nil p => exact .inl (by simp [emptyTrails,Trail.retarget])
    | @cons p r q a e t =>
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨r,by simp,List.mem_flatMap.mpr ⟨a,mem_weights (bd _ _ _ e),?_⟩⟩
      simp only [e,dite_eq_left]
      exact List.mem_map.mpr ⟨t,ih t (by change t.word.length+1≤k+1 at small; omega),rfl⟩

noncomputable def family (G : Graph (Fin N)) (p q : Fin N) (W B : Nat) : List (Scheme G p q) :=
  ((List.finRange N).flatMap fun r => (trails G p r W B).flatMap fun a =>
    (trails G r r W B).flatMap fun b => (trails G r q W B).map fun c =>
      (⟨r,a,b,c⟩ : Scheme G p q)).filter (fun s => decide (s.length≤B))

theorem mem_family {G : Graph (Fin N)} {W : Nat} (bd : ∀ p a q, G p a q → -(W:Int)≤a ∧ a≤W)
    (s : Scheme G p q) (h : s.length ≤ B) : s ∈ family G p q W B := by
  obtain ⟨r,a,b,c⟩ := s
  apply List.mem_filter.mpr
  refine ⟨?_,by simpa using h⟩
  change a.word.length+b.word.length+c.word.length ≤ B at h
  exact List.mem_flatMap.mpr ⟨r,by simp,List.mem_flatMap.mpr ⟨a,mem_trails bd _ _ (by omega),
    List.mem_flatMap.mpr ⟨b,mem_trails bd _ _ (by omega),
      List.mem_map.mpr ⟨c,mem_trails bd _ _ (by omega),rfl⟩⟩⟩⟩

def Trail.singletonWalk {G : Graph Q} (p : Q) (x : Int) (guard : 0≤x) : Walk G 0 where
  state _ := p
  value _ := x
  legal _ _ := guard
  step _ h := by omega

theorem realizes {G : Graph Q} (t : Trail G p q) (x : Int) (h : Legal x t.word) :
    ∃ (n : Nat) (w : Walk G n),
      w.state 0=p ∧ w.value 0=x ∧ w.state n=q ∧ w.value n=x+t.word.sum := by
  induction t generalizing x with
  | nil p => exact ⟨0,Trail.singletonWalk p x h,rfl,rfl,rfl,by simp [Trail.singletonWalk,Trail.word]⟩
  | @cons p r q a edge t ih =>
    obtain ⟨n,v,vs,v₀,vf,ve⟩ := ih (x+a) h.2
    have last : 0≤x+a := by
      cases t with
      | nil => exact h.2
      | cons _ _ _ => exact h.2.1
    let u : Walk G 1 := {
      state := fun i => if i=0 then p else r
      value := fun i => if i=0 then x else x+a
      legal := by intro i _; split <;> first | exact h.1 | exact last
      step := by
        intro i hi
        have eq : i=0 := by omega
        subst i
        simpa [show x+a-x=a by omega] using edge }
    have hs : u.state 1=v.state 0 := vs.symm
    have hx : u.value 1=v.value 0 := v₀.symm
    have start := Walk.join_start u v hs hx
    have endp := Walk.join_end u v hs hx
    refine ⟨_,u.join v hs hx,start.1,start.2,endp.1.trans vf,?_⟩
    rw [endp.2,ve]; simp [Trail.word,Int.add_assoc]

def Trail.repeat {G : Graph Q} (t : Trail G p p) : Nat → Trail G p p
  | 0 => .nil _
  | k+1 => t.append (Trail.repeat t k)

theorem Trail.repeat_word {G : Graph Q} (t : Trail G p p) (k : Nat) :
    (Trail.repeat t k).word = copies t.word k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Trail.repeat,Trail.append_word,copies,ih]

def Reachable (G : Graph Q) (p : Q) (x : Int) (q : Q) (y : Int) : Prop :=
  ∃ (n : Nat) (w : Walk G n), w.state 0=p ∧ w.value 0=x ∧ w.state n=q ∧ w.value n=y

theorem sound {G : Graph Q} (s : Scheme G p q) (h : s.joins x y) : Reachable G p x q y := by
  obtain ⟨k,legal,target⟩ := h
  let t := (s.pre.append (Trail.repeat s.loop k)).append s.post
  have tw : t.word = s.pre.word ++ copies s.loop.word k ++ s.post.word := by
    simp [t,Trail.append_word,Trail.repeat_word]
  obtain ⟨n,w,a,b,c,d⟩ := realizes t x (tw ▸ legal)
  exact ⟨n,w,a,b,c,by rwa [tw,target] at d⟩

/-- A single finite family for each control pair covers every counter pair, in
both directions. Every member is a genuine one-star scheme of polynomial written length. -/
theorem finite_scalar_flat {G : Graph (Fin N)} (W : Nat)
    (bd : ∀ p a q, G p a q → -(W:Int)≤a ∧ a≤W) (p q : Fin N) :
    ∃ F : List (Scheme G p q), (∀ s ∈ F, s.length ≤ bound N W) ∧
      ∀ x y, Reachable G p x q y ↔ ∃ s ∈ F, s.joins x y := by
  refine ⟨family G p q W (bound N W),?_,?_⟩
  · intro s hs; exact of_decide_eq_true (List.mem_filter.mp hs).2
  · intro x y
    constructor
    · rintro ⟨n,w,rfl,rfl,rfl,rfl⟩
      obtain ⟨s,small,h⟩ := scalar_flat w W bd
      exact ⟨s,mem_family bd s small,h⟩
    · rintro ⟨s,_,h⟩; exact sound s h

end Planar.Paths.ScalarFlat
