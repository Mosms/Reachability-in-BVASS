import AckermannBVASS.IntegerEffects
import AckermannBVASS.PhysicalProjection

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

def grade (h e : Effect d) : Int :=
  weightedEffect (d := 1) (fun j _ => h j) e 0

theorem grade_add (h a b : Effect d) : grade h (addEffect a b) = grade h a + grade h b := by
  unfold grade
  exact congrFun (weightedEffect_add (d := 1) (fun j _ => h j) a b) (0 : Fin 1)

theorem grade_zero (h : Effect d) : grade h (fun _ => 0) = 0 := by
  unfold grade
  exact congrFun (weightedEffect_zero (d := 1) (fun j _ => h j)) (0 : Fin 1)

theorem grade_neg (h a : Effect d) : grade h (negEffect a) = -grade h a := by
  unfold grade
  have eq : negEffect a = fun i => (-1)*a i := by funext j; simp [negEffect]
  rw [eq,weightedEffect_scale]
  simp

/-- Restriction on the signed grade at every prefix of a word. -/
def GradeSafe (row : Effect d) (S : Nat) (g : Int) (w : List (Effect d)) : Prop :=
  ∀ u v, w = u++v → -(S : Int) ≤ g+grade row (wordEffect u) ∧
    g+grade row (wordEffect u) ≤ (S : Int)

theorem EffectWalk.split_at_length {E : Q → Q → Effect d → Prop}
    {p q : Q} {w : List (Effect d)} (walk : EffectWalk E p q w)
    (u v : List (Effect d)) (split : w = u++v) :
    ∃ r, EffectWalk E p r u ∧ EffectWalk E r q v := by
  induction walk generalizing u v with
  | nil =>
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp split.symm
    exact ⟨_,.nil,.nil⟩
  | @cons p r a q w edge tail ih =>
    cases u with
    | nil =>
      have eq : a::w = v := split
      subst v
      exact ⟨p,.nil,.cons edge tail⟩
    | cons b u =>
      obtain ⟨eq,rest⟩ := List.cons.inj split
      subst b
      obtain ⟨s,front,back⟩ := ih u v rest
      exact ⟨s,.cons edge front,back⟩

/-- On a fixed grade slice, nonnegative grades of closed walks bound all
    relative grades along the path by the chosen return paths. -/
theorem grade_bounded_by_returns {E : Q → Q → Effect d → Prop} {p q : Q} {w : List (Effect d)}
    (walk : EffectWalk E p q w) (h : Effect d) (theta : Int)
    (finalGrade : grade h (wordEffect w) = theta)
    (closed : ∀ a g, EffectWalk E a a g → 0 ≤ grade h (wordEffect g))
    (returnLow : Q → List (Effect d)) (returnHigh : Q → List (Effect d))
    (lowPath : ∀ r, EffectWalk E r p (returnLow r))
    (highPath : ∀ r, EffectWalk E q r (returnHigh r))
    (S : Nat) (lo : ∀ r, grade h (wordEffect (returnLow r)) ≤ (S : Int))
    (hi : ∀ r, theta + grade h (wordEffect (returnHigh r)) ≤ (S : Int)) :
    GradeSafe h S 0 w := by
  intro u v eq
  obtain ⟨r,pre,post⟩ := walk.split_at_length u v eq
  have L := closed _ _ (pre.append (lowPath r))
  have H := closed _ _ (post.append (highPath r))
  rw [wordEffect_append,grade_add] at L H
  rw [eq,wordEffect_append,grade_add] at finalGrade
  have le := lo r
  have ge := hi r
  omega

def tagGrade (S : Nat) (t : Fin (2*S+1)) : Int := (t.val : Int)-(S : Int)

theorem grade_encode (S : Nat) (z : Int) (lo : -(S : Int) ≤ z) (hi : z ≤ (S : Int)) :
    ∃ t : Fin (2*S+1), tagGrade S t = z := by
  let u := (z+(S : Int)).toNat
  have fine : u < 2*S+1 := by dsimp [u]; omega
  refine ⟨⟨u,fine⟩,?_⟩
  simp only [tagGrade,u]
  omega

theorem tagGrade_injective {S : Nat} {a b : Fin (2*S+1)}
    (h : tagGrade S a = tagGrade S b) : a = b := by
  apply Fin.ext
  simp only [tagGrade] at h
  omega

def gradeEdges (row : Effect d) (S : Nat) (E : Q → Q → Effect d → Prop)
    (p q : Q × Fin (2*S+1)) (e : Effect d) : Prop :=
  E p.1 q.1 e ∧ tagGrade S q.2 = tagGrade S p.2 + grade row e

private theorem gradeSafe_tail {h : Effect d} {S : Nat} {g : Int} {a : Effect d} {w : List (Effect d)}
    (bound : GradeSafe h S g (a::w)) :
    GradeSafe h S (g+grade h a) w := by
  intro u v eq
  have a := bound (a::u) v (by rw [eq];rfl)
  rw [wordEffect_cons,grade_add] at a
  omega

private theorem gradeSafe_after_first {h : Effect d} {S : Nat} {g : Int} {a : Effect d} {w : List (Effect d)}
    (bound : GradeSafe h S g (a::w)) :
    -(S : Int) ≤ g+grade h a ∧ g+grade h a ≤ (S : Int) := by
  have h' := bound [a] w rfl
  have eq : wordEffect [a] = a := by funext j; simp [wordEffect]
  simpa [eq] using h'

theorem lift_grade_walk {E : Q → Q → Effect d → Prop} {p q : Q} {w : List (Effect d)}
    (walk : EffectWalk E p q w) (h : Effect d) (S : Nat)
    {a b : Fin (2*S+1)} (bound : GradeSafe h S (tagGrade S a) w)
    (ends : tagGrade S b = tagGrade S a + grade h (wordEffect w)) :
    EffectWalk (gradeEdges h S E) (p,a) (q,b) w := by
  induction walk generalizing a b with
  | nil =>
    have eq : tagGrade S b = tagGrade S a := by
      have empty : (wordEffect ([] : List (Effect d))) = (fun _ => 0) := rfl
      simpa [empty,grade_zero] using ends
    have same := tagGrade_injective eq
    subst b
    exact .nil
  | @cons p r e q w edge _ ih =>
    obtain ⟨lo,hi⟩ := gradeSafe_after_first bound
    obtain ⟨s,code⟩ := grade_encode S _ lo hi
    have rst := gradeSafe_tail bound
    rw [← code] at rst
    have final : tagGrade S b = tagGrade S s + grade h (wordEffect w) := by
      rw [wordEffect_cons,grade_add] at ends
      rw [code]
      omega
    exact .cons ⟨edge,code⟩ (ih rst final)

theorem gradeWalk_forget {E : Q → Q → Effect d → Prop} {p q : Q × Fin (2*S+1)}
    {w : List (Effect d)} {h : Effect d} (walk : EffectWalk (gradeEdges h S E) p q w) :
    EffectWalk E p.1 q.1 w ∧ tagGrade S q.2 = tagGrade S p.2+grade h (wordEffect w) := by
  induction walk with
  | @nil q =>
    refine ⟨.nil,?_⟩
    have empty : (wordEffect ([] : List (Effect d))) = (fun _ => 0) := rfl
    simp [empty,grade_zero]
  | @cons p r a q w edge _ ih =>
    obtain ⟨tail,endTail⟩ := ih
    refine ⟨.cons edge.1 tail,?_⟩
    rw [wordEffect_cons,grade_add,endTail,edge.2]
    omega

theorem grade_closed_zero {E : Q → Q → Effect d → Prop} {p : Q × Fin (2*S+1)}
    {w : List (Effect d)} {h : Effect d} (walk : EffectWalk (gradeEdges h S E) p p w) :
    grade h (wordEffect w) = 0 := by
  have h := (gradeWalk_forget walk).2
  omega

end AckermannBVASS
