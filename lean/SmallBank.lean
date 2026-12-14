import ShortTour
namespace AckermannBVASS.Joint
open PlaneRank UnaryPrune Small Eliminate

variable {V : OrdinaryVASS d}
local notation "ℓ" => V.shortCycles.length

theorem generator_abs (V : OrdinaryVASS d) (i : Fin V.shortCycles.length) (j : Fin d) :
    (V.generators i j).natAbs ≤ V.states * W V := by
  let e := V.shortCycles.get i
  obtain ⟨l,h⟩ := (V.shortCycles_correct e.1 e.2).mp (List.get_mem _ i)
  exact Nat.le_trans (wordEffect_abs_le e.2 j)
    (Nat.le_trans (mass_le h) (Nat.mul_le_mul_right _ l))

theorem offset_abs (i : Fin (ℓ+ℓ+1)) (j : Fin d) :
    (offsetKind V.generators i j).natAbs ≤ V.states * W V := by
  cases i using Fin.cases with
  | zero => simp [offsetKind]
  | succ i =>
    cases i using Fin.addCases with
    | left i => simpa [offsetKind] using generator_abs V i j
    | right i =>
      simp only [offsetKind,Fin.cases_succ,Fin.addCases_right,negEffect,Int.natAbs_neg]
      exact generator_abs V i j

def correction (V : OrdinaryVASS d) :=
  factor V.generators * (d*(V.states*W V + tourSize V 0 * W V))

theorem offset_adjust (p : Fin V.states) (c : Strong V) (i : Fin (ℓ+ℓ+1)) :
    ∃ z, weightedEffect V.generators z = addEffect (offsetKind V.generators i)
      (negEffect (wordEffect (tourWord p c (zero _)))) ∧ ∀ j, (z j).natAbs ≤ correction V := by
  have a : IntegerEffectSpan V.generators (offsetKind V.generators i) :=
    IntegerEffectSpan.of_signed ⟨[i],by funext j; simp [wordEffect]⟩
  have g := tour_walk p c (zero _)
  have b := V.closed_span p _ g
  obtain ⟨z,e,h⟩ := short_coeff (a.add b.neg)
  refine ⟨z,e,fun j => Nat.le_trans (h j) (Nat.mul_le_mul_left _ (edge_upper _ ?_))⟩
  intro t
  have l := Nat.le_trans (mass_le g)
    (Nat.mul_le_mul_right _ (tour_len p c (zero _) (K := 0) (fun _ => Nat.le_refl _)))
  apply Nat.le_trans (Int.natAbs_add_le ..)
  rw [negEffect,Int.natAbs_neg]
  exact Nat.add_le_add (offset_abs ..) (Nat.le_trans (wordEffect_abs_le ..) l)

def periodLimit (V : OrdinaryVASS d) (w : Effect d) :=
  (correction V+1) * weightLimit V.generators w
def bodyLimit (V : OrdinaryVASS d) (w : Effect d) :=
  tourSize V (correction V + periodLimit V w)

theorem small_bank (p : Fin V.states) (c : Strong V) (h : Strict V.generators w) :
    ∃ b : CycleBank V.edge p V.generators w, b.period ≤ periodLimit V w ∧
      ∀ i, (b.body i).length ≤ bodyLimit V w := by
  obtain ⟨k,pos,le,u,g,t,f⟩ := small_weights h
  let N := correction V + 1
  have each (i : Fin (ℓ+ℓ+1)) : ∃ v : List (Effect d),
      EffectWalk V.edge p p v ∧
      wordEffect v = addEffect (scaleEffect (N*k) w) (offsetKind V.generators i) ∧
      v.length ≤ bodyLimit V w := by
    obtain ⟨z,e,r⟩ := offset_adjust p c i
    let a : Vec ℓ := fun j => (z j + (N:Int)*u j).toNat
    have eq : intVec a = fun j => z j + (N:Int)*intVec u j := by
      funext j
      have lo := Nat.mul_le_mul_left N (show 1 ≤ u j from g j)
      rw [Nat.mul_one] at lo
      have := r j
      unfold intVec a
      apply Int.toNat_of_nonneg
      unfold N at *
      omega
    refine ⟨tourWord p c a,tour_walk ..,?_,tour_len p c a ?_⟩
    · rw [tour_effect,eq,weightedEffect_add,weightedEffect_scale,e,t]
      funext j
      simp only [addEffect,negEffect,scaleEffect,Int.natCast_mul,Int.mul_assoc]
      omega
    · intro j
      have b : N * u j ≤ periodLimit V w := Nat.mul_le_mul_left N (f j)
      have := r j
      unfold a
      omega
  exact ⟨⟨N*k,Nat.mul_pos (Nat.succ_pos _) pos,fun i => Classical.choose (each i),
    fun i => (Classical.choose_spec (each i)).1,fun i => (Classical.choose_spec (each i)).2.1⟩,
    Nat.mul_le_mul_left N le,fun i => (Classical.choose_spec (each i)).2.2⟩
end AckermannBVASS.Joint
