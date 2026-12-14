import SupplyBank
namespace AckermannBVASS.Inventory
open LinearBVASS Joint.Effective.Geometric Scheme
variable {H : Fin m → Effect d} {sel : Fin n → Fin d}

theorem weighted_abs {x : Effect m} (h : ∀ i j, (H i j).natAbs ≤ s)
    (l : ∀ i, (x i).natAbs ≤ B) (j : Fin d) :
    (weightedEffect H x j).natAbs ≤ m*(B*s) := by
  let f := fun i => fun j => x i * H i j
  have e : weightedEffect H x j = wordEffect ((List.finRange m).map f) j := by
    simp [weightedEffect,wordEffect,List.finRange,Function.comp_def,f]
  rw [e]
  generalize eq : List.finRange m = L
  suffices g : (wordEffect (L.map f) j).natAbs ≤ L.length*(B*s) by simpa [← eq] using g
  clear eq
  induction L with
  | nil => simp [wordEffect]
  | cons i L ih =>
    rw [List.map_cons,wordEffect_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    exact Nat.add_le_add (by unfold f; rw [Int.natAbs_mul]
                             exact Nat.mul_le_mul (l i) (h i j)) ih

theorem direction_size (sel : Fin n → Fin d) (h : ∀ i j, (H i j).natAbs ≤ s)
    (l : d ≤ s) (g : m ≤ s) :
    Sized (s*3+1+(s*3+1)+1) (Directions.formula sel H) := by
  constructor
  · rw [Directions.formula,nodes]
    apply Nat.succ_le_succ
    apply Nat.add_le_add
    · exact Nat.le_trans (list_nodes _ _ (k := 2) (fun _ _ => Nat.le_refl _))
        (by rw [List.length_finRange]; omega)
    apply Nat.le_trans (list_nodes _ _ (k := 2) ?_)
    · rw [List.length_finRange]; omega
    intro i _
    unfold Directions.constraint
    dsimp only
    split <;> simp [nodes]
  constructor
  · apply allOk
    intro i _
    exact (coord_term i).up (by omega)
  apply allOk
  intro i _
  unfold Directions.constraint
  dsimp only
  split <;> exact ⟨Nat.zero_le _,fun r => Nat.le_trans (h r i) (by omega)⟩

theorem chosen_size : ∃ k, ∀ {s d m n} {H : Fin m → Effect d} {sel : Fin n → Fin d} {x},
    d ≤ s → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) → Directions.choose sel H = some x →
    norm x ≤ budget 2 k s ∧ norm (Directions.vector H x) ≤ budget 2 k s := by
  obtain ⟨i,f⟩ := arithmetic_good
  have a : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s : Nat => s*3+1+(s*3+1)+1) := by elem_nat
  obtain ⟨j,g⟩ := y
  obtain ⟨r,b⟩ := a.plus (a.times (a.times a))
  refine ⟨j+i+r,?_⟩
  intro s d m n H sel x l t h e
  have minimal := ((Directions.formula sel H).minimalPoints_correct x).mp (List.mem_of_mem_head? e)
  obtain ⟨c,u,p⟩ := (Family.arithmetic (Directions.formula sel H)).covers x minimal.1
  have eq := minimal.2 _ c.base_mem (c.dominates_base x p)
  have z := ((f _ (Nat.le_trans t (by omega)) (direction_size sel h l t)).2 c u).2.1
  rw [eq] at z
  let v := budget 2 (j+i) s
  have b₁ : norm x ≤ v := by
    unfold v budget; rw [iterate_add]
    exact Nat.le_trans z (mono (Nat.le_refl _) (Nat.le_refl _) (g s))
  have b₂ : s ≤ v := LinearBVASS.grow ..
  have b₃ : v+v*(v*v) ≤ budget 2 (j+i+r) s := by
    unfold budget; rw [iterate_add]; exact b v
  refine ⟨by omega,Joint.norm_upper _ ?_⟩
  intro j
  have w := weighted_abs h (x := intVec x) (B := v)
    (fun i => by simpa [intVec] using Nat.le_trans (norm_covers x i) b₁) j
  have z := Nat.le_trans w (Nat.mul_le_mul (Nat.le_trans t b₂) (Nat.mul_le_mul_left _ b₂))
  unfold Directions.vector; omega
end AckermannBVASS.Inventory
