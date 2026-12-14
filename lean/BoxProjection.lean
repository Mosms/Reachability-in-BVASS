import BoxBoundary
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict

set_option maxHeartbeats 700000 in
theorem projection_safe (D : Nat) :
    ∃ k, ∀ {s d q y} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), d ≤ D → TableSize s T →
      let H := (data T (Scheme.paths (clockPaths D)) g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d+1) (Scheme.paths (clockPaths D))
      let N := Dimension.network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (pos : Pump.Positive H) (active : Residue.ActiveLeaves T)
        (rank : Dimension.Bound T (y+1)) (lower : Dimension.Lower D (d+1) y) (A : Directions.Boundary T H) (cost : Nat → Nat),
        (∀ b, s ≤ b → LowerWidth lower b (cost b)) →
        (∀ b, s ≤ b → BoundaryWidth A b (cost b)) →
        let R := iterate (layer D k cost) (d+1) (budget (max 2 D) k s)
        ∀ {M P}, ClosedAt M T P → DownSafe lower R M → WallSafe A R M P → Shield D R M →
        Backed M P solve
          (rankedSiblings solve bin g side cof rank lower active N tour pos A) := by
  have h := via_limit D
  obtain ⟨i',emp'⟩ := backed_empty D
  obtain ⟨p',ins'⟩ := backed_interior D
  obtain ⟨r',sep'⟩ := backed_sep D
  obtain ⟨i,emp⟩ := empty_cost h
  obtain ⟨j,child⟩ := children_cost h
  obtain ⟨p,insideStep⟩ := ranked_interior_fits h
  obtain ⟨r,sep⟩ := separated_cost h
  let k := i+j+p+r+i'+p'+r'
  refine ⟨k,?_⟩
  intro s d q y T g o bin le a H side cof gen solve N tour pos active rank lower A cost down boundary X M P hP low wall sh
  let V := Directions.demand solve N tour pos
  let R := fun n => iterate (layer D k cost) n (budget (max 2 D) k s)
  have grow (n) : R n ≤ R (n+1) := by
    unfold R; rw [iterate_succ_right]; exact layer_ge ..
  have start (n) : budget (max 2 D) k s ≤ R n := by
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih => exact Nat.le_trans ih (grow n)
  let run := fun {n} (sel : Fin n → Fin (d+1)) => rankedProjection solve T bin g side cof rank lower H N.base (N.charges bin active) V
    (Directions.classify solve N tour pos A) sel
  suffices aux : ∀ m n, n ≤ m → n ≤ s → ∀ (sel : Fin n → Fin (d+1)) (cl : Closed H sel),
      FitsOutput solve (R m) (run sel cl) ∧ (DownSafe lower (R m) M → WallSafe A (R m) M P →
        Shield D (R m) M → Backed M P solve (run sel cl)) from
    (aux _ _ (Nat.le_refl _) a.dim id (full_closed H)).2 low wall sh
  intro m
  induction m with
  | zero =>
    intro n l ns sel cl
    obtain rfl := Nat.eq_zero_of_le_zero l
    unfold run; rw [rankedProjection]
    refine ⟨?_,fun _ _ u => emp' a sel _ hP (u.down (mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)))⟩
    exact (emp a sel _).up (Nat.le_trans (mono (Nat.le_refl _) (by unfold k; omega)
      (Nat.le_refl _)) (start 0))
  | succ m ih =>
    have prev {n} (l : n ≤ m) (ns : n ≤ s) (sel : Fin n → Fin (d+1)) (cl : Closed H sel)
        (lo : DownSafe lower (R (m+1)) M) (wa : WallSafe A (R (m+1)) M P)
        (sh : Shield D (R (m+1)) M) :=
      (ih _ l ns sel cl).2 (lo.down (grow m))
        (fun _ _ _ _ a b => wa _ _ _ _ (Nat.le_trans a (grow m)) (Nat.le_trans b (grow m))) (sh.down (grow m))
    intro n l ns sel cl
    cases n with
    | zero => exact ⟨(ih _ (Nat.zero_le _) ns sel cl).1.up (grow m),prev (Nat.zero_le _) ns sel cl⟩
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
        exact (ih _ (by omega) (by omega) _ _).1
      let L := childrenFor (sel := sel) (b := project sel V) S f
      have hist' (lo : DownSafe lower (R (m+1)) M) (wa : WallSafe A (R (m+1)) M P)
          (sh : Shield D (R (m+1)) M) : ∀ c ∈ L, Backed M P solve c.data := by
        intro c a
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp a
        have lt := zeros_lt v.val (nonzero v.property)
        exact prev (n := (zerosOf v.val).length) (by omega) (by omega) _ _ lo wa sh
      have ready : Siblings.Ready sel T (project sel V) H N.base (past solve L) (inherited solve L) :=
        ⟨inherit_spec solve L,included_children (sel := sel) (b := project sel V)
          (T := T) S solve f,N.charges bin active⟩
      have eq : R (m+1) = budget (max 2 D) k (B+cost B) := iterate_succ_right .. 
      unfold run
      rw [rankedProjection]
      let C := Directions.classify solve N tour pos A sel cl
      let l₀ := Siblings.bound solve sel T (project sel V) H N.base (inherited solve L)
      let Q := fun out : Output sel T (project sel V) => FitsOutput solve (R (m+1)) out ∧
        (DownSafe lower (R (m+1)) M → WallSafe A (R (m+1)) M P → Shield D (R (m+1)) M → Backed M P solve out)
      change Q (Case.casesOn (motive := fun t => C = t →
        Output sel T (project sel V)) C
        (fun get _ => noDirection solve (saved solve L) ready (get l₀).form (get l₀).spec)
        (fun _ cone _ => rankedInterior solve g side cof rank lower 0 (saved solve L) ready cone bin)
        (Eq.refl C))
      unfold Q C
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
        refine ⟨?_,?_⟩
        case refine_2 =>
          intro lo wa sh
          obtain ⟨hs,ls⟩ := Backed.history (hist' lo wa sh)
          have big : B ≤ R (m+1) := by rw [eq]; exact Nat.le_trans (Nat.le_add_right ..) (LinearBVASS.grow ..)
          exact sep' (saved solve L) ready box.form box.spec (a.up st) (Nat.le_trans ns st)
            (Nat.le_trans le limit) (fun i => (bw i).up (Nat.le_add_left ..)) hs ls
            (wa sel cl no U (Nat.le_trans ns (Nat.le_trans sb big)) (Nat.le_trans le (Nat.le_trans inc big)))
            (sh.down (by rw [eq]; exact mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)))
        rw [eq]
        exact (sep (saved solve L) ready box.form box.spec (a.up st) (Nat.le_trans ns st)
          (Nat.le_trans le limit) (fun i => (bw i).up (Nat.le_add_left ..))
          (fun i => (hist i).up limit) (Nat.le_trans len limit)
          (fun z t => Nat.le_trans (sm z t) limit)).up
          (mono (Nat.le_refl _) (show r ≤ k by unfold k; omega) (Nat.le_refl _))
      | some x =>
        rw [classify_some solve N tour pos A sel cl e]
        have inc : budget (max 2 D) p (R m) ≤ B :=
          mono (Nat.le_refl _) (by unfold k; omega) (Nat.le_refl _)
        have red : LowerWidth lower (budget (max 2 D) p (R m)) (cost B) :=
          fun W b rank ht => down B sb W b rank (ht.up inc)
        have z := Directions.chosen sel H e
        have cone := N.cone sel (Directions.direction z) ⟨_,Directions.cast z⟩
          (Directions.tail N tour z) (Pump.uniform_negative solve N tour pos z)
        refine ⟨?_,?_⟩
        case refine_2 =>
          intro lo wa sh
          have big : budget (max 2 D) p' (R m) ≤ R (m+1) := by
            rw [eq]
            exact Nat.le_trans (mono (Nat.le_refl _) (show p' ≤ k by unfold k; omega) (Nat.le_refl _))
              (Nat.le_trans (Nat.le_add_right B (cost B)) (LinearBVASS.grow ..))
          exact ins' g o bin le (a.up sr) (Nat.le_trans ns sr) side cof gen tour pos sel e f rank lower 0 ready
            cone ok hP (hist' lo wa sh) (lo.down big) (sh.down big)
        rw [eq]
        exact (insideStep g o bin le (a.up sr) (Nat.le_trans ns sr) side cof gen tour pos
          sel e f rank lower 0 ready cone ok red).up
          (mono (Nat.le_refl _) (show p ≤ k by unfold k; omega) (Nat.add_le_add_right inc _))

end AckermannBVASS.ClockTM
