import SparseArithmetic
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}

variable {W A C : Nat} {u : List (Effect d)} {v : Effect d}

theorem replace_cycle (rank : Bound T 1) (incl : ∀ i j z, B i j z → Tail.edge T i j z)
    (e : Tail.edge T p r a) (eq : ∀ i, intVec y i = intVec x i + a i)
    (back : EffectWalk (fun i j z => B i j z ∧ ∃ t, Executes (Tail.edge T) r i y t) r p u)
    (ret : ∃ t, Executes (Tail.edge T) r p y t)
    (small : B p r b) (rep : B p r v)
    (cost : ∀ s l, u++[b] = s++l → ∀ i, - (C : Int) ≤ wordEffect s i)
    (mag : ∀ i, -(C : Int) ≤ wordEffect u i + v i ∧ wordEffect u i ≤ (C : Int))
    (pos : 0 < wordEffect (u++[b]) j) (cap : wordEffect (u++[b]) j ≤ (C : Int))
    (big : (C : Int)*C + C*C < wordEffect u j + v j)
    (gap : a j = v j + (n : Nat)*wordEffect (u++[b]) j) :
    Executes B p r x y := by
  let c := wordEffect (u++[b])
  have h := back.mono (fun i j z m => incl i j z m.1)
  have cyc := h.append (.cons (incl _ _ _ small) .nil)
  have l := common_line rank (h.append (.cons e .nil)) cyc
  have m := common_line rank (h.append (.cons (incl _ _ _ rep) .nil)) cyc
  have diff (i) : a i = v i + (n : Int)*c i := by
    have k := parallel_gap (n := n) l m pos (by rw [close_sum,close_sum,gap,Int.add_assoc]) i
    rw [close_sum,close_sum] at k
    unfold c
    omega
  have ample (i) : 0 ≤ c i ∧ (c i ≠ 0 → (C : Int) ≤ v i) := by
    have k := large_coordinate (i := i) m pos cap (by rw [close_sum]; exact big)
      (by rw [close_sum]; exact (mag i).1)
    rw [close_sum u v i] at k
    exact ⟨k.1,fun ne => by have := k.2 ne; have := (mag i).2; omega⟩
  have safe : prefixSafe (addEffect (intVec x) v) (u++[b]) := by
    intro s w spl i
    change 0 ≤ intVec x i + v i + wordEffect s i
    by_cases hz : c i = 0
    · have z := sparse_guard (y := y) rank (incl _ _ _ small) h
        (fun i j z m => ⟨incl i j z m.1,m.2⟩) ⟨small,ret⟩ back s w spl j i pos hz
      have d := diff i
      rw [hz,Int.mul_zero] at d
      have := eq i
      omega
    have := (ample i).2 hz
    have := cost _ _ spl i
    have : 0 ≤ intVec x i := Int.natCast_nonneg _
    omega
  refine ⟨v :: copyWord (u++[b]) n,.cons rep
    (((back.mono (fun _ _ _ g => g.1)).append (.cons small .nil)).copyWord n),
    .cons (fun _ => Int.natCast_nonneg _) ?_⟩
  have out : intVec y = addEffect (addEffect (intVec x) v) (scaleEffect n c) := by
    funext i; rw [eq i,diff i]; exact (Int.add_assoc ..).symm
  rw [out]
  exact cycle_insert (.of_prefixSafe safe) (fun i => (ample i).1) n

end AckermannBVASS.Joint.Effective.Geometric
