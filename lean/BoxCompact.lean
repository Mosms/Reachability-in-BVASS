import BoxBranch
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

variable {T : Table D d q} {P : Fin q → Vec d → Prop}

theorem ClosedAt.moreLeaves (h : ClosedAt B T P) {A : Sets D d q} (g : Safe B P A)
    (f : Component.Rule D d q → Bool) (l : List (Fin q)) :
    ClosedAt B (T.filter f ++ l.map (Component.leaf A)) P := by
  intro t m v x a sz L e c b
  rcases List.mem_append.mp m with m|m
  · exact h _ (List.mem_filter.mp m).1 _ _ a sz L e c b
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp m
  cases L with
  | cons => contradiction
  | nil =>
    have eq : x = v := by
      funext j
      have := b j
      simp [Component.leaf,sumList] at this
      omega
    subst x
    exact g p _ a

theorem ClosedAt.compact (h : ClosedAt B T P) (s : Fin m → Fin q)
    {solve : Unary.Solver D d} {le : d ≤ D}
    (g : Safe B P (Strata.levels T solve le 0)) (a : Safe B P (Strata.levels T solve le 1)) :
    ClosedAt B (Compact.table solve le T s) (fun i => P (s i)) := by
  intro t u v x cut sz L e c b
  simp only [Compact.table,List.mem_flatMap,List.mem_map] at u
  obtain ⟨is,_,r,_,t,u,rfl⟩ := u
  change L.map Prod.fst = is at e
  subst is
  cases L with
  | nil =>
    obtain rfl := List.mem_singleton.mp u
    have eq : x = v := by
      funext j
      have := b j
      simp [sumList] at this
      omega
    subst x
    exact a _ _ cut
  | cons z l =>
    cases l with
    | nil =>
      simp only [List.map,Compact.localRows,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq] at u
      obtain ⟨w,⟨m,src,tgt⟩,rfl⟩ := u
      change P (s r) x
      rw [← tgt]
      apply h.extend (s := id) (H := Strata.levels T solve le 0) g w m z.2 v x _ cut sz
      · intro j; have := b j; simp [sumList] at this; omega
      rw [src]; exact c z (by simp)
    | cons w l =>
      obtain ⟨y,o,rfl⟩ := List.mem_map.mp u
      apply h.label o cut sz ((z::w::l).map fun a => (s a.1,a.2))
      · simp [Function.comp_def]
      · intro i hi; obtain ⟨j,m,rfl⟩ := List.mem_map.mp hi; exact c j m
      simpa [Function.comp_def] using b

theorem compact_input {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → ∀ (le : d ≤ D) (o : Fin q),
      let solve := Family.solver (d := d) paths
      let U := Compact.table solve le T (Compact.name T o)
      let R := budget (max 2 D) k s
      TableSize R U := by
  obtain ⟨i,f⟩ := levels_width h
  obtain ⟨j,g⟩ := extension_elem
  obtain ⟨k,w⟩ := compact_elem
  refine ⟨i+j+k,?_⟩
  intro s d q T a le o solve U R
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) j B
  let E := budget (max 2 D) k C
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := LinearBVASS.grow ..
  have sc := Nat.le_trans sb bc
  have m := extension_size (a.up sb) (f a le (Nat.zero_le _))
  have inc : extensionSize B ≤ C := Nat.le_trans (g B)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have ext : UnaryRows C (Compact.lifted solve le T) :=
    ⟨Nat.le_trans m.len (by width_mono),fun t e j => Nat.le_trans (m.update t e j) inc,
      fun t e => (m.label t e).up inc⟩
  have atU : TableSize E U := (compact_size (a.up sc) ext
    (fun p => (f a le (Nat.le_refl 1) p).up bc) o).up
    (Nat.le_trans (w C) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  unfold R budget; rw [iterate_add,iterate_add]; exact atU

theorem core_safe (hd : 2 ≤ D) (a : Nat) :
    ∃ k, ∀ {i s d q r B} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (branch : BranchAt D d r) (bin : Rank.Binary (system T)) (rank : Bound T r)
      (p : Fin q) (conn : Component.Connected T p)
      (fork : Nonempty (Fork (system T) (q-1) p)) (cof : Cofinal (system T) p),
      max 2 D ≤ i → (∀ {u C}, Shield D (budget i a u) C → BranchSafe branch u C) →
      TableSize s T → ∀ {P}, ClosedAt B T P → Shield D (budget i k s) B →
      ∀ x, Cut B B (Dimension.core (Family.solver (via D)) le branch T bin rank p conn fork cof).form x → P p x := by
  obtain ⟨m,f⟩ := core_input (via_limit D)
  obtain ⟨n,g⟩ := compact_input (via_limit D)
  obtain ⟨j,z⟩ := levels_safe hd
  refine ⟨m+a+n+j,?_⟩
  intro i s d q r B T le branch bin rank p conn fork cof di run ht P cl sh x cut
  have d' := Nat.le_trans (Nat.le_max_right 2 D) di
  have pre := sh.down (mono d' (show j ≤ m+a+n+j by omega) (Nat.le_refl s))
  have cu := cl.compact (Compact.name T p) (z ht le (Nat.zero_le _) cl pre) (z ht le (Nat.le_refl _) cl pre)
  have su := g ht le p
  have zu := z su le (Nat.zero_le _) cu (sh.down (Nat.le_trans
    (mono d' (Nat.le_refl j) (mono di (Nat.le_refl n) (Nat.le_refl s)))
    (Nat.le_trans (subsequent j (Nat.le_refl (budget i n s))) (mono (Nat.le_refl _) (by omega) (Nat.le_refl _)))))
  have cv := cu.moreLeaves zu (fun t => !t.1.children.isEmpty)
    ((List.finRange _).filter (Active.test (Family.solver (via D)) (Compact.table (Family.solver (via D)) le T (Compact.name T p))))
  have rr : BranchSafe branch (budget (max 2 D) m s) B := run (sh.down (Nat.le_trans (subsequent a (mono di (Nat.le_refl m) (Nat.le_refl s)))
    (mono (Nat.le_refl _) (by omega) (Nat.le_refl _))))
  simp only [Dimension.core,Active.restore] at cut
  obtain ⟨b,_,h⟩ := Cut.union cut
  have eq := Compact.named T p
  cases b
  · rw [← eq]
    revert h
    apply rr _ _ _ _ _ _ _ (f ht le p).1 cv
  rw [← eq]; exact zu _ _ h
end AckermannBVASS.ClockTM
