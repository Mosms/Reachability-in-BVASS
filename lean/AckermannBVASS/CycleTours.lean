import AckermannBVASS.EventualEffects

namespace AckermannBVASS

theorem weightedEffect_blocks (H₁ : Fin k → Effect d) (H₂ : Fin l → Effect d)
    (u : Fin (k+l) → Int) :
    weightedEffect (Fin.addCases H₁ H₂) u =
      addEffect (weightedEffect H₁ (fun i => u (i.castAdd l)))
        (weightedEffect H₂ (fun i => u (i.natAdd k))) := by
  funext j
  unfold weightedEffect addEffect
  rw [List.ofFn_add,List.sum_append]
  have cast (i : Fin k) : Fin.castLE (Nat.le_add_right k l) i = i.castAdd l := rfl
  simp only [cast]
  simp only [Fin.addCases_left,Fin.addCases_right]

/-- Move a visit to the common state by walking there and back. -/
theorem TourEffectTail.connect {E : Q → Q → Effect d → Prop} {p o : Q} {H : Fin k → Effect d}
    {offset : Effect d} {out back : List (Effect d)}
    (visit : TourEffectTail E p H offset) (go : EffectWalk E o p out)
    (returnWalk : EffectWalk E p o back) :
    TourEffectTail E o H (addEffect (wordEffect out) (addEffect offset (wordEffect back))) := by
  intro u v hu hv
  obtain ⟨N,hN⟩ := visit u v hu hv
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨body,cycle,eq⟩ := hN n hn
  refine ⟨out++body++back,(go.append cycle).append returnWalk,?_⟩
  rw [wordEffect_append,wordEffect_append,eq]
  funext j
  simp only [addEffect]
  omega

theorem TourEffectTail.join {E : Q → Q → Effect d → Prop} {o : Q}
    {H₁ : Fin k → Effect d} {H₂ : Fin l → Effect d} {c₁ c₂ : Effect d}
    (h₁ : TourEffectTail E o H₁ c₁) (h₂ : TourEffectTail E o H₂ c₂) :
    TourEffectTail E o (Fin.addCases H₁ H₂) (addEffect c₁ c₂) := by
  intro u v hu hv
  obtain ⟨N₁,f₁⟩ := h₁ (fun i => u (i.castAdd l)) (fun i => v (i.castAdd l))
    (fun i => hu _) (fun i => hv _)
  obtain ⟨N₂,f₂⟩ := h₂ (fun i => u (i.natAdd k)) (fun i => v (i.natAdd k))
    (fun i => hu _) (fun i => hv _)
  refine ⟨max N₁ N₂,fun n hn => ?_⟩
  obtain ⟨word₁,w₁,eq₁⟩ := f₁ n (Nat.le_trans (Nat.le_max_left ..) hn)
  obtain ⟨word₂,w₂,eq₂⟩ := f₂ n (Nat.le_trans (Nat.le_max_right ..) hn)
  refine ⟨word₁++word₂,w₁.append w₂,?_⟩
  rw [wordEffect_append,eq₁,eq₂,weightedEffect_blocks]
  funext j
  simp only [addEffect]
  omega

def copyWord (w : List (Effect d)) : Nat → List (Effect d)
  | 0 => []
  | n+1 => w ++ copyWord w n

theorem EffectWalk.copyWord {E : Q → Q → Effect d → Prop} {p : Q} {w : List (Effect d)}
    (cycle : EffectWalk E p p w) (n : Nat) : EffectWalk E p p (AckermannBVASS.copyWord w n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact cycle.append ih

theorem copyWord_effect (w : List (Effect d)) (n : Nat) :
    wordEffect (copyWord w n) = scaleEffect n (wordEffect w) := by
  induction n with
  | zero => funext j; simp [copyWord,wordEffect,scaleEffect]
  | succ n ih =>
    rw [copyWord,wordEffect_append,ih]
    funext j
    simp only [addEffect,scaleEffect,Int.natCast_succ,Int.add_mul,Int.one_mul]
    omega

/-- One actual cycle contributes a single generator and an empty base word. -/
theorem TourEffectTail.single {E : Q → Q → Effect d → Prop} {p : Q} {w : List (Effect d)}
    (cycle : EffectWalk E p p w) :
    TourEffectTail E p (fun _ : Fin 1 => wordEffect w) (fun _ => 0) := by
  intro u v hu hv
  refine ⟨0,fun n _ => ?_⟩
  let a := u 0 + (n : Int)*v 0
  have h0 : 0 ≤ a := Int.add_nonneg (hu 0)
    (Int.mul_nonneg (Int.natCast_nonneg _) (Int.le_of_lt (hv 0)))
  refine ⟨copyWord w a.toNat,cycle.copyWord _,?_⟩
  rw [copyWord_effect]
  funext j
  simp [weightedEffect,List.ofFn_succ,scaleEffect,addEffect,Int.toNat_of_nonneg h0,a]

/-- The offset of a tour belongs to the span if every actual closed effect does. -/
theorem TourEffectTail.offset_in_span {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} {offset : Effect d} (tour : TourEffectTail E o H offset)
    (span : ∀ w, EffectWalk E o o w → IntegerEffectSpan H (wordEffect w)) :
    IntegerEffectSpan H offset := by
  obtain ⟨N,hN⟩ := tour (fun _ => 0) (fun _ => 1) (fun _ => Int.le_refl _)
    (fun _ => by decide)
  obtain ⟨w,hw,eq⟩ := hN N (Nat.le_refl _)
  let u : Fin k → Int := fun _ => 0+(N : Int)*1
  have displacement : IntegerEffectSpan H (weightedEffect H u) := ⟨u,rfl⟩
  have h := (span w hw).add displacement.neg
  rw [eq] at h
  have cancel : addEffect (addEffect offset (weightedEffect H u)) (negEffect (weightedEffect H u)) =
      offset := by
    funext j
    simp only [addEffect,negEffect]
    omega
  rw [cancel] at h
  exact h

end AckermannBVASS
