import SmallDirection
namespace AckermannBVASS.Joint
open PlaneRank

theorem copy_length (w : List (Effect d)) (k : Nat) : (copyWord w k).length = k*w.length := by
  induction k with
  | zero => simp [copyWord]
  | succ k ih => simp [copyWord,ih,Nat.succ_mul,Nat.add_comm]

variable {V : OrdinaryVASS d} (p : Fin V.states) (c : Strong V)
local notation "ι" => Fin V.shortCycles.length

def visit (i : ι) (n : Nat) :=
  let e := V.shortCycles.get i
  (route V p e.1 c).val ++ copyWord e.2 n ++ (route V e.1 p c).val

theorem visit_walk (i : ι) (n : Nat) : EffectWalk V.edge p p (visit p c i n) := by
  let e := V.shortCycles.get i
  have g := ((V.shortCycles_correct e.1 e.2).mp (List.get_mem V.shortCycles i)).2
  exact ((route V p e.1 c).property.2.append (g.copyWord n)).append (route V e.1 p c).property.2

theorem visit_len (i : ι) (n : Nat) :
    (visit p c i n).length ≤ V.states + n*V.states + V.states := by
  let e := V.shortCycles.get i
  have g := ((V.shortCycles_correct e.1 e.2).mp (List.get_mem V.shortCycles i)).1
  simp only [visit,List.length_append,copy_length]
  exact Nat.add_le_add (Nat.add_le_add (route V p e.1 c).property.1
    (Nat.mul_le_mul_left _ g)) (route V e.1 p c).property.1

def tourWord (z : Vec V.shortCycles.length) :=
  (List.finRange V.shortCycles.length).flatMap fun i => visit p c i (z i)

theorem tour_walk (z : Vec V.shortCycles.length) : EffectWalk V.edge p p (tourWord p c z) := by
  unfold tourWord
  generalize List.finRange _ = l
  induction l with
  | nil => exact .nil
  | cons i l ih => exact (visit_walk p c i _).append ih

def tourSize (V : OrdinaryVASS d) (K : Nat) :=
  V.shortCycles.length * (V.states + K*V.states + V.states)

theorem tour_len (z : Vec V.shortCycles.length) (h : ∀ i, z i ≤ K) :
    (tourWord p c z).length ≤ tourSize V K := by
  unfold tourWord tourSize
  apply Nat.le_trans (flat_bound _ _ (n := V.states + K*V.states + V.states) ?_)
  · simp
  intro i
  exact Nat.le_trans (visit_len p c i _) (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (h i)) _) _)

theorem tour_effect (z : Vec V.shortCycles.length) :
    wordEffect (tourWord p c z) = addEffect (wordEffect (tourWord p c (zero _)))
      (weightedEffect V.generators (intVec z)) := by
  have e : weightedEffect V.generators (intVec z) =
      wordEffect ((List.finRange V.shortCycles.length).map
        (fun i => scaleEffect (z i) (V.generators i))) := by
    funext j
    simp [List.finRange,weightedEffect,intVec,wordEffect,scaleEffect,Function.comp_def]
  rw [e]
  unfold tourWord
  generalize List.finRange _ = l
  induction l with
  | nil => funext j; simp [wordEffect,addEffect]
  | cons i l ih =>
    rw [List.flatMap_cons,List.flatMap_cons,wordEffect_append,wordEffect_append,ih,
      List.map_cons,wordEffect_cons]
    have a : wordEffect (visit p c i (z i)) =
        addEffect (wordEffect (visit p c i (zero _ i))) (scaleEffect (z i) (V.generators i)) := by
      simp only [visit,wordEffect_append,copyWord_effect,zero]
      change addEffect (addEffect _ (scaleEffect _ (V.generators i))) _ = _
      funext j; simp [addEffect,scaleEffect,Int.add_right_comm]
    rw [a]
    funext j; simp only [addEffect]; omega
end AckermannBVASS.Joint
