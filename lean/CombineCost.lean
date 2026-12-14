import InheritanceCost
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Trees LinearBVASS Joint.Effective.Geometric

theorem children_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q), Rank.Binary (system T) → TableSize s T → n ≤ s →
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let N := Dimension.network (Family.solver paths) g o side cof gen
      ∀ (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin (d+1)),
        let solve := Family.solver (d := d+1) paths
        let b := project sel (Directions.demand solve N tour pos)
        let S := Cosets.charts sel H N.base
        ∀ (f : ∀ v ∈ Siblings.periods S, Output (fun i => sel ((zerosOf v).get i)) T
            (project (zerosOf v).get b)),
        let L := childrenFor (sel := sel) (b := b) S f
        (∀ v h, FitsOutput solve s (f v h)) →
        let R := budget (max 2 D) k s
        (∀ p i, (N.base p i).natAbs ≤ R) ∧
        (∀ p, Width R (previous (past solve L) p)) ∧
        (saved solve L).entries.length ≤ R ∧
        (∀ u ∈ (saved solve L).entries, norm u.2 ≤ R) ∧
        Siblings.bound solve sel T b H N.base (inherited solve L) ≤ R := by
  obtain ⟨i,u⟩ := network_cost h
  obtain ⟨j,z⟩ := state_plan h
  obtain ⟨k,w⟩ := child_elem
  obtain ⟨p,step⟩ := projection_cost h
  refine ⟨i+j+k+p,?_⟩
  intro s d q n T g o bin a ns H side cof gen N tour pos sel solve b S f L ok R
  let B := budget (max 2 D) (i+j) s
  let C := budget (max 2 D) k B
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := LinearBVASS.grow ..
  have sc := Nat.le_trans sb bc
  have base (p y) : (N.base p y).natAbs ≤ B := Nat.le_trans (u g o side cof gen a p y)
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  obtain ⟨_,len,abs,_⟩ := z g o o a
  have inc : budget (max 2 D) j s ≤ B := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
  have count : L.length ≤ childCount B := by
    rw [show L = childrenFor (sel := sel) (b := b) S f from rfl,childrenFor,List.length_map,
      List.length_attach]
    exact period_count sel (Nat.le_trans ns sb) (Nat.le_trans len inc) (Nat.le_trans a.states sb)
      (fun i j => Nat.le_trans (abs i j) inc) base
  have good (c) (m : c ∈ L) : FitsOutput solve B c.data := by
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨len,small,hist⟩ := ok v.val v.property
    exact ⟨Nat.le_trans len sb,fun y m => Nat.le_trans (small y m) sb,fun p => (hist p).up sb⟩
  obtain ⟨size,small,hist⟩ := saved_size count good
  have cap : childSize B ≤ C :=
    Nat.le_trans (w B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have eq : R = budget (max 2 D) p C := by unfold R C B budget; simp only [iterate_add]
  have cr : C ≤ R := eq.symm ▸ LinearBVASS.grow ..
  have lim := Nat.le_trans cap cr
  have base' (p i) := Nat.le_trans (base p i) bc
  refine ⟨fun p i => Nat.le_trans (base' p i) cr,fun p => (hist p).up lim,
    Nat.le_trans size lim,fun u m => Nat.le_trans (small u m) lim,?_⟩
  rw [eq]
  apply step g o (a.up sc) (Nat.le_trans ns sc) bin N tour pos sel _ base'
  · rw [← (saved solve L).spec,restrictList,List.length_map]
    exact Nat.le_trans size cap
  intro z m
  rw [← (saved solve L).spec] at m
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp m
  exact Joint.norm_upper _ (fun i => Nat.le_trans (norm_covers y.2 (sel i))
    (Nat.le_trans (small y t) cap))

theorem combine_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), TableSize s T → n ≤ s →
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let N := Dimension.network (Family.solver paths) g o side cof gen
      ∀ (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin (d+1)) {x}, Directions.choose sel H = some x →
        let solve := Family.solver (d := d+1) paths
        let b := project sel (Directions.demand solve N tour pos)
        let S := Cosets.charts sel H N.base
        ∀ (f : ∀ v ∈ Siblings.periods S, Output (fun i => sel ((zerosOf v).get i)) T
            (project (zerosOf v).get b)),
        let L := childrenFor (sel := sel) (b := b) S f
        ∀ (low : Reindex.Engine D d) (j : Fin n)
          (r : Ready sel T b H N.base (past solve L) (inherited solve L))
          (cone : Cone sel T b H (Directions.vector H x)),
        let out := interior solve low j (saved solve L) r cone bin
        (∀ v h, FitsOutput solve s (f v h)) →
        let R := budget (max 2 D) k s
        out.marks.length ≤ R ∧ (out.lifts solve).length ≤ R ∧
          BoundedLifts sel (withLeaves T out.entries) out.marks R ∧
          ∀ u ∈ out.lifts solve, norm u.2 ≤ R := by
  obtain ⟨i,f₁⟩ := children_cost h
  obtain ⟨j,f₂⟩ := interior_step h
  refine ⟨i+j,?_⟩
  intro s d q n T g o bin a ns H side cof gen N tour pos sel x chosen solve b S f L
    low idx r cone out ok R
  obtain ⟨base,hist,len,sm,_⟩ := f₁ g o bin a ns side cof gen tour pos sel f ok
  have inc : s ≤ budget (max 2 D) i s := LinearBVASS.grow ..
  unfold R budget; rw [iterate_add]
  exact f₂ g o bin (a.up inc) (Nat.le_trans ns inc) N tour pos sel chosen low idx
    (saved solve L) r cone base hist len sm
end AckermannBVASS.Inventory
