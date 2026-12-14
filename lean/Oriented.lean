import Shadow
namespace AckermannBVASS.Joint.PlaneRank
open Scheme
open Planar.Paths.Cone (signed)
open Planar.Paths.MultiLoops (compatible)
variable {V : OrdinaryVASS d} {p q : Fin V.states} {s : Fin d → Bool}

inductive Plan (V : OrdinaryVASS d) (s : Fin d → Bool) :
    Fin V.states → Fin V.states → Word d → Nat → Prop where
  | nil {p : Fin V.states} : Plan V s p p [] 0
  | cons {p q r : Fin V.states} (k : Nat) (h : EffectWalk V.edge p r u) :
    (k = 0 ∨ (p = r ∧ compatible s (wordEffect u))) → Plan V s r q w m →
    Plan V s p q (Scheme.copies u (k+1) ++ w) (u.length+1+m)

theorem Plan.walk (h : Plan V s p q w m) : EffectWalk V.edge p q w := by
  induction h with
  | nil => exact .nil
  | cons k h ok _ ih =>
    apply EffectWalk.append _ ih
    rcases ok with rfl | ⟨rfl,_⟩
    · exact h
    exact closed_copies h _

theorem mass_le (h : EffectWalk V.edge p q u) :
    wordMagnitude u ≤ u.length * UnaryPrune.W V :=
  Scheme.word_cost (V := V) ((boundedWords_correct ..).mpr ⟨Nat.le_refl _,V.walk_symbols h⟩)

theorem copies_value (u : Word d) (k : Nat) (j : Fin d) :
    wordEffect (Scheme.copies u k) j = wordEffect u j * (k : Int) := by
  simpa [addEffect,Scheme.advance] using congrFun (word_copies (fun _ => 0) u k) j

theorem signed_block (h : EffectWalk V.edge p q u)
    (ok : k = 0 ∨ (p = q ∧ compatible s (wordEffect u))) (j : Fin d) :
    -((u.length*UnaryPrune.W V : Nat) : Int) ≤ signed (s j) (wordEffect (Scheme.copies u (k+1)) j) := by
  rw [copies_value]
  rcases ok with rfl|⟨_,sign⟩
  · have := Nat.le_trans (wordEffect_abs_le u j) (mass_le h)
    cases s j <;> simp [signed] <;> omega
  have hn := Int.mul_nonneg (sign j) (Int.natCast_nonneg (k+1))
  cases e : s j <;> simp only [signed,e,Bool.false_eq_true,↓reduceIte,Int.neg_mul] at hn ⊢ <;> omega

theorem Plan.net (h : Plan V s p q w m) (j : Fin d) :
    -((m*UnaryPrune.W V : Nat) : Int) ≤ signed (s j) (wordEffect w j) := by
  induction h with
  | nil => simp [wordEffect,signed]
  | cons k h ok _ ih =>
    have a := signed_block h ok j
    rw [wordEffect_append,Nat.add_mul,Nat.succ_mul]
    cases e : s j <;> simp only [signed,e,Bool.false_eq_true,↓reduceIte,addEffect] at a ih ⊢ <;> omega

def Funded (s : Fin d → Bool) (x y : Effect d) (C : Nat) :=
  ∀ j, (C : Int) ≤ if s j then x j else y j

theorem paid_block {p q : Fin V.states} (ok : k = 0 ∨ (p = q ∧ compatible s (wordEffect u)))
    (fund : Funded s x (Scheme.advance x u (k+1)) (wordMagnitude u)) :
    Trace x (Scheme.copies u (k+1)) (Scheme.advance x u (k+1)) := by
  have safe (l : Nat) (le : l ≤ k) : prefixSafe (Scheme.advance x u l) u := by
    intro a b e j
    have m := fund j
    have la := wordEffect_abs_le a j
    have lb := wordEffect_abs_le b j
    have eq : wordEffect u j = wordEffect a j + wordEffect b j := by rw [e,wordEffect_append]; rfl
    have split : wordMagnitude u = wordMagnitude a + wordMagnitude b := by rw [e,wordMagnitude_append]
    rw [advance_next] at m
    simp only [addEffect,Scheme.advance] at m ⊢
    rcases ok with rfl|⟨_,g⟩
    · have : l = 0 := by omega
      subst l
      split at m <;> simp at m ⊢ <;> omega
    have pos := g j
    cases z : s j with
    | true =>
      simp [z,signed] at pos m
      have := Int.mul_nonneg pos (Int.natCast_nonneg l)
      omega
    | false =>
      simp [z,signed] at pos m
      have extra := Int.mul_nonpos_of_nonpos_of_nonneg (show wordEffect u j ≤ 0 by omega)
        (show 0 ≤ (k : Int)-l by omega)
      rw [Int.mul_sub] at extra
      omega
  exact repeated.mpr ⟨by simpa using safe 0 (Nat.zero_le _),safe k (Nat.le_refl _),rfl⟩
end AckermannBVASS.Joint.PlaneRank
