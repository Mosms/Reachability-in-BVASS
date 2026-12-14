import ProjectedWalk

namespace AckermannBVASS.Tail

def Direction (sel : Fin n → Fin d) (w : Vec d) :=
  ∀ i, w i = 0 ↔ ∃ j, sel j = i

def shift (a : Effect d) (w : Vec d) (k : Nat) := addEffect a (scaleEffect k (intVec w))

def limit (a : Effect d) (u : List (Effect d)) (B : Nat) :=
  edgeMagnitude a + 2 * wordMagnitude u + B

variable {sel : Fin n → Fin d} {w : Vec d} {x z : Vec n} {u : List (Effect d)}
  {a : Effect d} {B k : Nat}

theorem off (h : limit a u B ≤ k) (hw : w i ≠ 0) :
    (2 * wordMagnitude u : Nat) + (B : Int) ≤ shift a w k i := by
  have inc := Nat.mul_le_mul_left k (show 1 ≤ w i by omega)
  rw [Nat.mul_one] at inc
  have := edge_abs_le a i
  unfold limit at h
  simp only [shift,addEffect,scaleEffect,intVec,← Int.natCast_mul]
  omega

theorem lift (dir : Direction sel w) (eq : mask sel a = intVec z)
    (tr : Trace (intVec x) (u.map (mask sel)) (intVec z))
    (high : ∀ j, B ≤ x j) (le : limit a u B ≤ k) :
    ∃ y t : Vec d, (∀ j, B ≤ y j) ∧ project sel t = z ∧ intVec t = shift a w k ∧
      intVec y = addEffect (shift a w k) (negEffect (wordEffect u)) ∧
      Trace (intVec y) u (intVec t) := by
  let v := shift a w k
  let r := addEffect v (negEffect (wordEffect u))
  have target (j : Fin n) : v (sel j) = z j := by
    have e : a (sel j) = z j := congrFun eq j
    simp [v,shift,addEffect,scaleEffect,intVec,(dir _).mpr ⟨j,rfl⟩,e]
  have source (j : Fin n) : r (sel j) = x j := by
    have h := congrFun tr.output j
    simp only [addEffect,sum_mask,intVec] at h
    simp only [r,addEffect,negEffect,target]
    omega
  have far (i : Fin d) (h : w i ≠ 0) : (wordMagnitude u : Int) + B ≤ r i := by
    have g : (2 * wordMagnitude u : Nat) + (B : Int) ≤ v i := off le h
    have := wordEffect_abs_le u i
    simp only [r,addEffect,negEffect]
    omega
  have big (i : Fin d) : (B : Int) ≤ r i := by
    by_cases h : w i = 0
    · obtain ⟨j,rfl⟩ := (dir i).mp h
      rw [source]; exact Int.ofNat_le.mpr (high j)
    · have := far i h; omega
  have safe : prefixSafe r u := by
    intro l s e i
    by_cases h : w i = 0
    · obtain ⟨j,rfl⟩ := (dir i).mp h
      rw [source]
      have p := tr.prefixSafe (l.map (mask sel)) (s.map (mask sel))
        (by rw [e,List.map_append]) j
      simpa only [intVec,sum_mask] using p
    · have g := far i h
      rw [e,wordMagnitude_append] at g
      have := wordEffect_abs_le l i
      omega
  have output : v = addEffect r (wordEffect u) := by
    funext j
    simp only [r,addEffect,negEffect]
    omega
  have tr' := Trace.iff_prefix.mpr ⟨safe,output⟩
  let y : Vec d := fun i => (r i).toNat
  let t : Vec d := fun i => (v i).toNat
  have hy : intVec y = r := funext fun i => Int.toNat_of_nonneg (tr'.start_nonneg i)
  have ht : intVec t = v := funext fun i => Int.toNat_of_nonneg
    (by rw [output]; exact safe u [] (by simp) i)
  refine ⟨y,t,fun j => Int.ofNat_le.mp ?_,?_,ht,hy,by rw [hy,ht]; exact tr'⟩
  · change (B : Int) ≤ intVec y j
    rw [hy]; exact big j
  · funext j
    exact Int.ofNat_inj.mp ((congrFun ht (sel j)).trans (target j))

end AckermannBVASS.Tail
