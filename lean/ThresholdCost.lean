import PumpMagnitude
namespace AckermannBVASS.Pump
open Rows Siblings Inventory Residue Directions Tail LinearBVASS Joint.Effective.Geometric

def Paid (solve : Unary.Solver D d) (T : Table D d q) (H : Fin m → Effect d) (R : Nat) :=
  ∀ {n} (sel : Fin n → Fin d) {x}, Directions.choose sel H = some x →
    ∀ {p} (hit : Possible T sel p),
    let w := (obtainWord solve T sel hit).val
    EffectWalk (short T R) p p w ∧ volume w ≤ R

theorem paid_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Rank.Binary (system T) → Positive (data T paths g o).H →
        Paid (Family.solver paths) T (data T paths g o).H (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := pump_radius h
  obtain ⟨j,r⟩ := words_bound h
  refine ⟨i+j,?_⟩
  intro s d q T g o a b pos n sel x e p hit
  obtain ⟨l,le,m⟩ := f g o p a b pos sel e hit
  unfold budget; rw [iterate_add]
  exact r (a.up (LinearBVASS.grow ..)) le m

variable {H : Fin m → Effect d} {T : Table D d q} (solve : Unary.Solver D d)
  (N : Network T H) (tour : Tour N) (pos : Positive H)

theorem one_cost (paid : Paid solve T H R) (v : Vec d) (p : Fin q) :
    cost solve N tour pos v p ≤ R := by
  unfold cost; dsimp only
  split
  · exact Nat.zero_le _
  rename_i x e
  exact Nat.le_trans (Nat.le_add_left ..)
    (paid _ e (possible N tour pos (chosen _ _ e) p)).2

theorem threshold_upper (paid : Paid solve T H R) :
    threshold solve N tour pos ≤ 2^d*(q*R) := by
  have f (v : Vec d) : ((List.finRange q).map (cost solve N tour pos v)).sum ≤ q*R := by
    simpa only [List.length_finRange] using Joint.PlaneRank.sum_map (List.finRange q)
      (cost solve N tour pos v) (fun p _ => one_cost solve N tour pos paid v p)
  exact Nat.le_trans (Joint.PlaneRank.sum_map _ _ (fun v _ => f v))
    (by rw [Small.box_length]; exact Nat.le_refl _)

theorem paid_negative (paid : Paid solve T H R) {sel : Fin n → Fin d} (ok : Valid sel H u) (p : Fin q) :
    SmallNegative sel (short T R) (fun _ => threshold solve N tour pos) p R := by
  let s := (zerosOf (code sel)).get
  have valid : Valid s H u := by
    unfold Valid s
    rw [seen_code]
    exact ok
  have lim := bound solve N tour pos _ (code_mem sel) p

  cases e : choose s H with
  | none => exact (missing s H e ⟨u,valid⟩).elim
  | some v =>
    let w := obtainWord solve T s (possible N tour pos (chosen s H e) p)
    have le : wordMagnitude w.val ≤ threshold solve N tour pos := by
      apply Nat.le_trans _ lim
      unfold cost
      dsimp only
      split
      · rename_i bad
        exact False.elim (by rw [show choose (zerosOf (code sel)).get H = some v from e] at bad; contradiction)
      · rename_i other
        have same := Option.some.inj (e.symm.trans other)
        subst v
        exact Nat.le_refl _
    have g : EffectWalk (short T R) p p w.val ∧ volume w.val ≤ R :=
      paid s e (possible N tour pos (chosen s H e) p)
    refine ⟨w.val,g.1,?_,fun _ => le,Nat.le_trans (Nat.le_add_right ..) g.2,
      Nat.le_trans (Nat.le_add_left ..) g.2⟩
    intro j
    have mem : seen s (sel j) = true := by
      unfold s
      rw [seen_code]
      exact (seen_spec ..).mpr ⟨j,rfl⟩
    obtain ⟨i,hi⟩ := (seen_spec ..).mp mem
    rw [sum_mask,← hi]
    exact w.property.2 i


theorem threshold_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Rank.Binary (system T) →
      ∀ (N : Network T (data T paths g o).H) (tour : Tour N) (pos : Positive (data T paths g o).H),
      threshold (Family.solver paths) N tour pos ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := paid_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,b⟩ := ((LinearBVASS.fixed 2).power x).times (x.times x)
  refine ⟨i+j,?_⟩
  intro s d q T g o a bin N tour pos
  let R := budget (max 2 D) i s
  have l : s ≤ R := LinearBVASS.grow ..
  apply Nat.le_trans (threshold_upper _ N tour pos (f g o a bin pos))
  have e : 2^d*(q*R) ≤ 2^R*(R*R) :=
    Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.le_trans a.dim l))
      (Nat.mul_le_mul_right _ (Nat.le_trans a.states l))
  unfold budget; rw [iterate_add]
  exact Nat.le_trans (Nat.le_trans e (b R))
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Pump
