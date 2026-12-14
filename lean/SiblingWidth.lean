import InteriorFits
namespace AckermannBVASS.Inventory
open Rows Siblings Trees LinearBVASS Joint.Effective.Geometric

def layer (D k : Nat) (cost : Nat → Nat) (s : Nat) :=
  let B := budget (max 2 D) k s
  budget (max 2 D) k (B+cost B)

theorem layer_ge (D k : Nat) (cost : Nat → Nat) (s : Nat) :
    s ≤ layer D k cost s :=
  Nat.le_trans (LinearBVASS.grow ..) (Nat.le_trans (Nat.le_add_right ..) (LinearBVASS.grow ..))

def BoundaryWidth {T : Table D d q} {H : Fin m → Effect d}
    (A : Directions.Boundary T H) (s t : Nat) :=
  ∀ {n} (sel : Fin (n+1) → Fin d) (cl : Closed H sel) no L, n+1 ≤ s → L ≤ s →
    ∀ p, Width t ((A sel cl no L).form p)

variable {T : Table D d q} {H : Fin m → Effect d}

theorem classify_none (solve : Unary.Solver D d) (N : Residue.Network T H)
    (tour : Directions.Tour N) (pos : Pump.Positive H) (A : Directions.Boundary T H)
    (sel : Fin (n+1) → Fin d) (cl : Closed H sel) (e : Directions.choose sel H = none) :
    Directions.classify solve N tour pos A sel cl =
      .separated (A sel cl (Directions.missing sel H e)) := by
  unfold Directions.classify
  split
  · rfl
  · rename_i h; rw [e] at h; contradiction

theorem classify_some (solve : Unary.Solver D d) (N : Residue.Network T H)
    (tour : Directions.Tour N) (pos : Pump.Positive H) (A : Directions.Boundary T H)
    (sel : Fin (n+1) → Fin d) (cl : Closed H sel) (e : Directions.choose sel H = some x) :
    let z := Directions.chosen sel H e
    Directions.classify solve N tour pos A sel cl =
      .interior (Directions.vector H x) (N.cone sel (Directions.direction z) ⟨_,Directions.cast z⟩
          (Directions.tail N tour z) (Pump.uniform_negative solve N tour pos z)) := by
  dsimp only
  unfold Directions.classify
  split
  · rename_i h; rw [e] at h; contradiction
  · rename_i h; rw [e] at h; cases h; rfl

set_option maxHeartbeats 320000 in
theorem sibling_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), TableSize s T →
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d+1) paths
      let N := Dimension.network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (pos : Pump.Positive H) (active : Residue.ActiveLeaves T)
        (low : Reindex.Engine D d) (A : Directions.Boundary T H) (cost : Nat → Nat),
        (∀ b, s ≤ b → ReducedWidth low b (cost b)) →
        (∀ b, s ≤ b → BoundaryWidth A b (cost b)) →
        FitsOutput solve (iterate (layer D k cost) (d+1) (budget (max 2 D) k s))
          (Directions.siblings solve low bin active N tour pos A) := by
  obtain ⟨i,emp⟩ := empty_cost h
  obtain ⟨j,child⟩ := children_cost h
  obtain ⟨p,insideStep⟩ := interior_fits h
  obtain ⟨r,sep⟩ := separated_cost h
  let k := i+j+p+r
  refine ⟨k,?_⟩
  intro s d q T g o bin a H side cof gen solve N tour pos active low A cost down boundary
  let V := Directions.demand solve N tour pos
  let R := fun n => iterate (layer D k cost) n (budget (max 2 D) k s)
  have grow (n) : R n ≤ R (n+1) := by
    unfold R; rw [iterate_succ_right]; exact layer_ge ..
  have start (n) : budget (max 2 D) k s ≤ R n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (grow n)
  let run := @solveProjection D d q _ solve low T bin H N.base (N.charges bin active) V
    (Directions.classify solve N tour pos A)
  suffices aux : ∀ m n, n ≤ m → n ≤ s → ∀ (sel : Fin n → Fin (d+1)) (cl : Closed H sel),
      FitsOutput solve (R m) (run sel cl) from aux _ _ (Nat.le_refl _) a.dim id (full_closed H)
  intro m
  induction m with
  | zero =>
    intro n l ns sel cl
    obtain rfl := Nat.eq_zero_of_le_zero l
    unfold run; rw [solveProjection]
    exact (emp a sel _).up (Nat.le_trans (mono (Nat.le_refl _) (by unfold k; omega)
      (Nat.le_refl _)) (start 0))
  | succ m ih =>
    intro n l ns sel cl
    cases n with
    | zero => exact (ih _ (Nat.zero_le _) ns sel cl).up (grow m)
    | succ n =>
      let B := budget (max 2 D) k (R m)
      have sr := Nat.le_trans (LinearBVASS.grow ..) (start m)
      have rb : R m ≤ B := LinearBVASS.grow ..
      have sb := Nat.le_trans sr rb
      let S := Cosets.charts sel H N.base
      let f := fun v (e : v ∈ Siblings.periods S) =>
        run (fun i => sel ((zerosOf v).get i)) (child_closed cl e)
      have ok (v) (e : v ∈ Siblings.periods S) : FitsOutput solve (R m) (f v e) := by
        have lt := zeros_lt v (nonzero e)
        exact ih _ (by omega) (by omega) _ _
      let L := childrenFor (sel := sel) (b := project sel V) S f
      have ready : Ready sel T (project sel V) H N.base (past solve L) (inherited solve L) :=
        ⟨inherit_spec solve L,included_children (sel := sel) (b := project sel V)
          (T := T) S solve f,N.charges bin active⟩
      have eq : R (m+1) = budget (max 2 D) k (B+cost B) := iterate_succ_right .. 
      rw [eq]
      unfold run
      rw [solveProjection]
      let C := Directions.classify solve N tour pos A sel cl
      let l₀ := Siblings.bound solve sel T (project sel V) H N.base (inherited solve L)
      change FitsOutput solve _ (Case.casesOn (motive := fun t => C = t →
        Output sel T (project sel V)) C
        (fun get _ => noDirection solve (saved solve L) ready (get l₀).form (get l₀).spec)
        (fun _ cone _ => interior solve low 0 (saved solve L) ready cone bin)
        (Eq.refl C))
      unfold C
      cases e : Directions.choose sel H with
      | none =>
        rw [classify_none solve N tour pos A sel cl e]
        obtain ⟨_,hist,len,sm,le⟩ := child g o bin (a.up sr) (Nat.le_trans ns sr)
          side cof gen tour pos sel f ok
        have inc : budget (max 2 D) j (R m) ≤ B :=
          mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)
        let U := Siblings.bound solve sel T (project sel V) H N.base (inherited solve L)
        let no := Directions.missing sel H e
        let box := A sel cl no U
        have bw := boundary B sb sel cl no U (Nat.le_trans ns sb) (Nat.le_trans le inc)
        have st : s ≤ B+cost B := Nat.le_trans sb (Nat.le_add_right ..)
        have limit := Nat.le_trans inc (Nat.le_add_right B (cost B))
        exact (sep (saved solve L) ready box.form box.spec (a.up st) (Nat.le_trans ns st)
          (Nat.le_trans le limit) (fun i => (bw i).up (Nat.le_add_left ..))
          (fun i => (hist i).up limit) (Nat.le_trans len limit)
          (fun z t => Nat.le_trans (sm z t) limit)).up
          (mono (Nat.le_refl _) (show r ≤ k by unfold k; omega) (Nat.le_refl _))
      | some x =>
        rw [classify_some solve N tour pos A sel cl e]
        have inc : budget (max 2 D) p (R m) ≤ B :=
          mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)
        have red : ReducedWidth low (budget (max 2 D) p (R m)) (cost B) :=
          fun W b ht => down B sb W b (ht.up inc)
        have z := Directions.chosen sel H e
        have cone := N.cone sel (Directions.direction z) ⟨_,Directions.cast z⟩
          (Directions.tail N tour z) (Pump.uniform_negative solve N tour pos z)
        exact (insideStep g o bin (a.up sr) (Nat.le_trans ns sr) side cof gen tour pos
          sel e f low 0 ready cone ok red).up
          (mono (Nat.le_refl _) (show p ≤ k by unfold k; omega) (Nat.add_le_add_right inc _))
end AckermannBVASS.Inventory
