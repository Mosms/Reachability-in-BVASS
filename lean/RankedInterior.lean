import BoundaryCost
import RankedSolver
import ClockedProgram
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Trees LinearBVASS Joint.Effective.Geometric

theorem ranked_interior_fits {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n y} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), d ≤ D → TableSize s T → n ≤ s →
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
        ∀ (rank : Dimension.Bound T (y+1)) (lower : Dimension.Lower D (d+1) y) (j : Fin n)
          (r : Ready sel T b H N.base (past solve L) (inherited solve L))
          (cone : Cone sel T b H (Directions.vector H x)),
        let out := rankedInterior solve g side cof rank lower j (saved solve L) r cone bin
        (∀ v h, FitsOutput solve s (f v h)) →
        ∀ {t}, LowerWidth lower (budget (max 2 D) k s) t →
        FitsOutput solve (budget (max 2 D) k (budget (max 2 D) k s + t)) out := by
  obtain ⟨i,u⟩ := children_cost h
  obtain ⟨j,v⟩ := combine_cost h
  obtain ⟨p,c⟩ := store_elem
  have x : Elementary id (fun x : Nat => x) := initial fun _ => Nat.le_refl _
  obtain ⟨l,y⟩ := (LinearBVASS.fixed 2).plus (x.plus x)
  let k := i+p+j+l
  refine ⟨k,?_⟩
  intro s d q n y₀ T g o bin le a ns H side cof gen N tour pos sel x chosen solve b S f L
    rank lower idx r cone out ok t run
  obtain ⟨_,hist,_,_,le'⟩ := u g o bin a ns side cof gen tour pos sel f ok
  obtain ⟨_,len,_,sm⟩ := v g o bin a ns side cof gen tour pos sel chosen f (clockedEngine D d le) idx r cone ok
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) k s
  have sb : s ≤ B := LinearBVASS.grow ..
  have level : compiledSize B ≤ C := by
    apply Nat.le_trans (c B)
    apply Nat.le_trans _ (mono (Nat.le_refl _) (show i+p ≤ k by unfold k; omega) (Nat.le_refl _))
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)
  have inc : budget (max 2 D) j s ≤ budget (max 2 D) k (C+t) :=
    mono (Nat.le_refl _) (by unfold k; omega)
      (Nat.le_trans (LinearBVASS.grow ..) (Nat.le_add_right ..))
  refine ⟨Nat.le_trans len inc,fun z m => Nat.le_trans (sm z m) inc,?_⟩
  intro p'
  let R := Siblings.bound solve sel T b H N.base (inherited solve L)
  let E := previous (past solve L)
  let test := Store.filterAt solve sel T b R E (Cosets.eligible sel H N.base)
    (clearAt (past solve L)) (inherited solve L)
  have table := (compiled_size (a.up sb) sel (Nat.le_trans ns sb) test le' hist).up level
  have drop : Dimension.Bound (Store.compiled R test sel T E) y₀ :=
    (Dimension.stored sel idx g side cof (Store.allowed q n R test)
      (fun p z e => ((interior_input solve r cone).safe p z e).1) rank).2
  have bound := run _ (Store.binary _ _ _ _) drop table
  have bc : B ≤ C := Nat.le_trans (by unfold compiledSize; omega) level
  have ans := answer_size test (fun p => (hist p).up (Nat.le_trans bc (Nat.le_add_right C t)))
    (Nat.le_trans table.states (Nat.le_add_right ..)) (fun i => (bound i).up (Nat.le_add_left ..)) p'
  exact ans.up (Nat.le_trans (y _) (mono (Nat.le_max_left ..) (by unfold k; omega) (Nat.le_refl _)))
end AckermannBVASS.Inventory
