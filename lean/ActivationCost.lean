import PaidLift
namespace AckermannBVASS.Inventory
open Rows Siblings Tail LinearBVASS Joint.Effective.Geometric

theorem activation_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → n ≤ s → Rank.Binary (system T) →
      let H := (data T paths g o).H
      ∀ (N : Residue.Network T H) (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin d) {x}, Directions.choose sel H = some x →
        let solve := Family.solver (d := d) paths
        let b := project sel (Directions.demand solve N tour pos)
        ∀ (C : List (Mark q d)) (L : List (Mark q n)) (l : Nat),
        Cosets.charges T H N.base → (∀ p i, (N.base p i).natAbs ≤ s) →
        C.length ≤ s → (∀ u ∈ C, Reach (system T) u.1 u.2) → (∀ u ∈ C, norm u.2 ≤ s) →
        L.length ≤ s → (∀ z ∈ L, norm z.2 ≤ s ∧ Cosets.eligible sel H N.base z.1 z.2 = true) →
        l ≤ s → BoundedLifts sel (withLeaves T C)
          (loop solve sel T b l L (restrictList sel C)) (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := prepare_bank h
  obtain ⟨j,u⟩ := route_budget h
  obtain ⟨r,v⟩ := Pump.threshold_cost h
  obtain ⟨m,z⟩ := reverse_budget h
  obtain ⟨k,w⟩ := paid_lift h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨p,b⟩ := (x.plus x).plus (LinearBVASS.fixed 1)
  have y : Elementary id (fun s : Nat => (s+1)^s*(s+1)) := by elem_nat
  obtain ⟨t,e⟩ := y
  let a := p+m+i+j+r
  refine ⟨a+k+t,?_⟩
  intro s d q n T g o ht ns bin H N tour pos sel x chosen solve demand C L l
    charge base cl valid cn ll good ls
  let R := budget (max 2 D) a s
  have inc (i) (le : i ≤ a) : budget (max 2 D) i s ≤ R :=
    mono (Nat.le_refl _) le (Nat.le_refl _)
  have first : s+s+1 ≤ budget (max 2 D) p s :=
    Nat.le_trans (b s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sr : s ≤ R := LinearBVASS.grow ..
  have br : norm demand ≤ R := Joint.norm_upper _ (fun _ =>
    Nat.le_trans (v g o ht bin N tour pos) (inc r (by unfold a; omega)))
  have seq : (L++restrictList sel C).length ≤ s+s+1 := by
    rw [List.length_append,restrictList,List.length_map]; omega
  have marks (y) (q : y ∈ L++restrictList sel C) : norm y.2 ≤ s+s+1 := by
    rcases List.mem_append.mp q with e | e
    · have := (good y e).1; omega
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp e
    exact Nat.le_trans (norm_proj c.2 sel) (Nat.le_trans (cn _ hc) (by omega))
  obtain ⟨tags,mass⟩ := z sel _ (ht.up (show s ≤ s+s+1 by omega)) (by omega) seq marks
  let P := budget (max 2 D) m (s+s+1)
  have pr : P ≤ R := by
    apply Nat.le_trans _ (inc (p+m) (by unfold a; omega))
    unfold P budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) first
  have c := Directions.chosen _ _ chosen
  have cone : Cone sel T demand H (Directions.vector H x) :=
    N.cone sel (Directions.direction c) ⟨_,Directions.cast c⟩
      (Directions.tail N tour c) (Pump.uniform_negative solve N tour pos c)
  let A := budget (max 2 D) k R
  have ready (y) (q : y ∈ L) : ∃ G : LiftData sel (withLeaves T C) demand y A, G.factor P P ≤ A :=
    w (ht.up sr) (Nat.le_trans ns sr) pr pr br (fun i => Nat.le_trans (base _ i) sr)
      (Nat.le_trans (good _ q).1 sr) valid cone charge (good _ q).2
      ((f g o y.1 ht bin sel chosen).up (inc i (by unfold a; omega)))
      (upgrade_routes (u g o y.1 ht ns bin N tour pos sel c) (inc j (by unfold a; omega)))
  have sa := Nat.le_trans sr (LinearBVASS.grow (max 2 D) k R)
  have one : 1 ≤ A := Nat.le_trans (Nat.le_trans (by omega) first)
    (Nat.le_trans (inc p (by unfold a; omega)) (LinearBVASS.grow ..))
  apply (activation_height tags mass ready (Nat.le_refl A) one
    (fun y q => Nat.le_trans (cn y q) sa) l).up
  apply Nat.le_trans (Nat.sub_le ..)
  apply Nat.le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.succ_pos A)
    (Nat.le_trans ls sa)))
  have eq : budget (max 2 D) (a+k+t) s = budget (max 2 D) t A := by
    unfold A R budget; simp only [iterate_add]
  rw [eq]
  exact Nat.le_trans (e A) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Inventory
