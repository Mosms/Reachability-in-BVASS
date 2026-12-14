import Arithmetic
import AckermannBVASS.OrdinaryCycles

namespace AckermannBVASS.Scheme

abbrev Word (d : Nat) := List (Effect d)

def advance (x : Effect d) (w : Word d) (k : Nat) : Effect d :=
  fun j => x j + wordEffect w j * (k : Int)

@[simp] theorem advance_zero (x : Effect d) (w : Word d) : advance x w 0 = x := by
  funext j; simp [advance]

theorem advance_next (x : Effect d) (w : Word d) (k : Nat) :
    advance x w (k+1) = addEffect (advance x w k) (wordEffect w) := by
  funext j; simp [advance,addEffect,Int.mul_add,Int.add_assoc]

def copies (w : Word d) : Nat → Word d
  | 0 => []
  | k+1 => copies w k ++ w

theorem closed_copies {V : OrdinaryVASS d} {p : Fin V.states} {w : Word d} (h : EffectWalk V.edge p p w) (k : Nat) :
    EffectWalk V.edge p p (copies w k) := by
  induction k with
  | zero => exact .nil
  | succ _ ih => exact ih.append h

theorem trace_split {x z : Effect d} {u v : Word d} (t : Trace x (u++v) z) :
    Trace x u (addEffect x (wordEffect u)) ∧ Trace (addEffect x (wordEffect u)) v z := by
  have a : prefixSafe x u := fun s r eq j => t.prefixSafe s (r++v) (by rw [eq,List.append_assoc]) j
  refine ⟨Trace.of_prefixSafe a,Trace.iff_prefix.mpr ⟨?_,?_⟩⟩
  · intro s r eq j
    have h := t.prefixSafe (u++s) r (by rw [eq,List.append_assoc]) j
    simpa only [wordEffect_append,addEffect,Int.add_assoc] using h
  · rw [t.output,wordEffect_append]
    funext j; simp [addEffect,Int.add_assoc]

theorem word_copies (x : Effect d) (w : Word d) (k : Nat) :
    addEffect x (wordEffect (copies w k)) = advance x w k := by
  induction k with
  | zero => funext j; simp [copies,wordEffect,addEffect]
  | succ k ih =>
    rw [copies,wordEffect_append,advance_next,← ih]
    funext j; simp [addEffect,Int.add_assoc]

theorem between {x : Effect d} {w : Word d} {k : Nat} (a : prefixSafe x w)
    (b : prefixSafe (advance x w k) w) (i : Nat) (le : i ≤ k) :
    prefixSafe (advance x w i) w := by
  intro u v eq j
  have lo := a u v eq j
  have hi := b u v eq j
  unfold advance at *
  by_cases h : 0 ≤ wordEffect w j
  · have := Int.mul_nonneg h (Int.natCast_nonneg i)
    omega
  · have hh := Int.mul_nonpos_of_nonpos_of_nonneg (show wordEffect w j ≤ 0 by omega)
      (show 0 ≤ (k : Int)-i by omega)
    rw [Int.mul_sub] at hh
    omega

theorem repeated {x z : Effect d} {w : Word d} {k : Nat} :
    Trace x (copies w (k+1)) z ↔
    prefixSafe x w ∧ prefixSafe (advance x w k) w ∧ z = advance x w (k+1) := by
  induction k generalizing z with
  | zero => simp [copies,advance_next,Trace.iff_prefix]
  | succ k ih =>
    constructor
    · intro t
      obtain ⟨left,right⟩ := trace_split (u := copies w (k+1)) (v := w) t
      rw [word_copies] at left right
      exact ⟨(ih.mp left).1,right.prefixSafe,t.output.trans (word_copies ..)⟩
    · rintro ⟨a,b,rfl⟩
      rw [copies,advance_next]
      exact (ih.mpr ⟨a,between a b k (by omega),rfl⟩).append (Trace.of_prefixSafe b)

end AckermannBVASS.Scheme
