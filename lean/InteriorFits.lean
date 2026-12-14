import DeleteOutput
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Trees LinearBVASS Joint.Effective.Geometric

theorem FitsOutput.up {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n}
    {solve : Unary.Solver D d} {out : Output sel T b}
    (h : FitsOutput solve s out) (l : s ≤ t) : FitsOutput solve t out :=
  ⟨Nat.le_trans h.1 l,fun u m => Nat.le_trans (h.2.1 u m) l,fun p => (h.2.2 p).up l⟩

theorem interior_fits {paths : Family.Paths D} (h : PathLimit paths) :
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
        ∀ {t}, ReducedWidth low (budget (max 2 D) k s) t →
        FitsOutput solve (budget (max 2 D) k (budget (max 2 D) k s + t)) out := by
  obtain ⟨i,u⟩ := children_cost h
  obtain ⟨j,v⟩ := combine_cost h
  obtain ⟨p,c⟩ := store_elem.plus (copy_elem.compose (p := compiledSize) store_elem)
  obtain ⟨l,y⟩ := failure_elem
  let k := i+p+j+l
  refine ⟨k,?_⟩
  intro s d q n T g o bin a ns H side cof gen N tour pos sel x chosen solve b S f L
    low idx r cone out ok t run
  obtain ⟨_,hist,_,_,le⟩ := u g o bin a ns side cof gen tour pos sel f ok
  obtain ⟨_,len,_,sm⟩ := v g o bin a ns side cof gen tour pos sel chosen f low idx r cone ok
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) k s
  have sb : s ≤ B := LinearBVASS.grow ..
  have level : compiledSize B + copySize (compiledSize B) ≤ C := by
    apply Nat.le_trans (c B)
    apply Nat.le_trans _ (mono (Nat.le_refl _) (show i+p ≤ k by unfold k; omega) (Nat.le_refl _))
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)
  have reduced : ReducedWidth low (copySize (compiledSize B)) t :=
    fun V bin ht => run V bin (ht.up (Nat.le_trans (Nat.le_add_left ..) level))
  have inc : budget (max 2 D) j s ≤ budget (max 2 D) k (C+t) :=
    mono (Nat.le_refl _) (by unfold k; omega)
      (Nat.le_trans (LinearBVASS.grow ..) (Nat.le_add_right ..))
  refine ⟨Nat.le_trans len inc,fun z m => Nat.le_trans (sm z m) inc,?_⟩
  intro p'
  have w := resolve_size (a.up sb) solve sel b (Nat.le_trans ns sb) le hist
    (Cosets.eligible sel H N.base) (clearAt (past solve L)) (inherited solve L) idx reduced p'
  exact w.up (Nat.le_trans (y _) (mono (Nat.le_max_left ..) (by unfold k; omega)
    (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right ..) level) _)))
end AckermannBVASS.Inventory
