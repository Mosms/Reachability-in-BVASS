import AckermannBVASS.EndpointPumping

namespace AckermannBVASS

def reverseEdges (E : Q → Q → Effect d → Prop) : Q → Q → Effect d → Prop :=
  fun p q a => E q p (negEffect a)

def reverseWord (w : List (Effect d)) : List (Effect d) := w.reverse.map negEffect

theorem reverseWord_cons (a : Effect d) (w : List (Effect d)) :
    reverseWord (a::w) = reverseWord w ++ [negEffect a] := by
  simp [reverseWord,List.reverse_cons]

theorem wordEffect_reverseWord (w : List (Effect d)) :
    wordEffect (reverseWord w) = negEffect (wordEffect w) := by
  induction w with
  | nil => funext j; simp [reverseWord,wordEffect,negEffect]
  | cons a w ih =>
    rw [reverseWord_cons,wordEffect_append,ih,wordEffect_cons]
    funext j
    simp only [addEffect,negEffect,wordEffect,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    omega

theorem EffectWalk.reverse_walk {E : Q → Q → Effect d → Prop} (h : EffectWalk E p q w) :
    EffectWalk (reverseEdges E) q p (reverseWord w) := by
  induction h with
  | nil => exact .nil
  | @cons p q a r w edge _ ih =>
    rw [reverseWord_cons]
    have backwards : reverseEdges E q p (negEffect a) := by
      have eq : negEffect (negEffect a) = a := by funext j; simp [negEffect]
      change E p q (negEffect (negEffect a))
      rwa [eq]
    exact ih.append (.cons backwards .nil)

theorem EffectWalk.unreverse_walk {E : Q → Q → Effect d → Prop}
    (h : EffectWalk (reverseEdges E) p q w) : EffectWalk E q p (reverseWord w) := by
  have eq : reverseEdges (reverseEdges E) = E := by
    funext p q a
    change E p q (negEffect (negEffect a)) = E p q a
    have h' : negEffect (negEffect a) = a := by funext j; simp [negEffect]
    rw [h']
  simpa only [eq] using h.reverse_walk

theorem Trace.reverse_trace {x y : Effect d} {w : List (Effect d)}
    (forward : Trace x w y) : Trace y (reverseWord w) x := by
  induction forward with
  | nil safe => exact .nil safe
  | @cons x a w y safe continuation ih =>
    have start : ∀ j, 0 ≤ addEffect x a j := continuation.start_nonneg
    have last : Trace (addEffect x a) [negEffect a] x := by
      apply Trace.cons start
      have eq : addEffect (addEffect x a) (negEffect a) = x := by
        funext j
        simp only [addEffect,negEffect]
        omega
      rw [eq]
      exact .nil safe
    rw [reverseWord_cons]
    exact ih.append last

theorem Executes.reverse_run {E : Q → Q → Effect d → Prop}
    (h : Executes E p q x y) : Executes (reverseEdges E) q p y x := by
  obtain ⟨w,walk,trace⟩ := h
  exact ⟨reverseWord w,walk.reverse_walk,trace.reverse_trace⟩

theorem Executes.unreverse_run {E : Q → Q → Effect d → Prop}
    (h : Executes (reverseEdges E) p q x y) : Executes E q p y x := by
  obtain ⟨w,walk,trace⟩ := h
  exact ⟨reverseWord w,walk.unreverse_walk,trace.reverse_trace⟩

end AckermannBVASS
