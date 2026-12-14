import ProjectionCost
import SampleCost
namespace AckermannBVASS.Inventory
open Rows Siblings Tail Trees LinearBVASS Joint.Effective.Geometric

theorem interior_step {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), TableSize s T → n ≤ s →
      let H := (data T paths g o).H
      ∀ (N : Residue.Network T H) (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin (d+1)) {x}, Directions.choose sel H = some x →
        let solve := Family.solver (d := d+1) paths
        let b := project sel (Directions.demand solve N tour pos)
        ∀ {P M} (low : Reindex.Engine D d) (j : Fin n) (saved : Saved sel T M)
          (r : Ready sel T b H N.base P M) (cone : Cone sel T b H (Directions.vector H x)),
        let out := interior solve low j saved r cone bin
        (∀ p i, (N.base p i).natAbs ≤ s) → (∀ p, Width s (previous P p)) →
        saved.entries.length ≤ s → (∀ u ∈ saved.entries, norm u.2 ≤ s) →
        let R := budget (max 2 D) k s
        out.marks.length ≤ R ∧ (out.lifts solve).length ≤ R ∧
          BoundedLifts sel (withLeaves T out.entries) out.marks R ∧
          ∀ u ∈ out.lifts solve, norm u.2 ≤ R := by
  obtain ⟨i,f⟩ := projection_cost h
  obtain ⟨j,z⟩ := sample_cost h
  obtain ⟨k,v⟩ := interior_cost h
  refine ⟨i+j+k,?_⟩
  intro s d q n T g o bin a ns H N tour pos sel u e solve b P M low idx saved r cone out
    base hist len sm R
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) j B
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := LinearBVASS.grow ..
  have sc := Nat.le_trans sb bc
  have ml : M.length ≤ s := by rw [← saved.spec,restrictList,List.length_map]; exact len
  have ms (z) (m : z ∈ M) : norm z.2 ≤ s := by
    rw [← saved.spec] at m
    obtain ⟨y,t,rfl⟩ := List.mem_map.mp m
    exact Joint.norm_upper _ (fun i => Nat.le_trans (norm_covers y.2 (sel i)) (sm y t))
  let l := Siblings.bound solve sel T b H N.base M
  have region : l ≤ B := f g o a ns bin N tour pos sel M base ml ms
  let L := lifts sel l (Store.sample sel T l (previous P)) solve
  have entries : out.entries = L ++ saved.entries := rfl
  obtain ⟨count,small⟩ := z (a.up sb) (Nat.le_trans ns sb) region
    (fun p => (hist p).up sb) sel
  have lc : out.entries.length ≤ C := by
    rw [entries,List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.le_trans len sb) _) count
  have mc (y) (t : y ∈ out.entries) : norm y.2 ≤ C := by
    rw [entries] at t
    rcases List.mem_append.mp t with m | m
    · exact small y m
    exact Nat.le_trans (sm y m) sc
  have eq : R = budget (max 2 D) k C := by unfold R C B budget; simp only [iterate_add]
  rw [eq]
  exact v g o bin (a.up sc) (Nat.le_trans ns sc) N tour pos sel e low idx saved r cone
    (fun p i => Nat.le_trans (base p i) sc) (Nat.le_trans region bc) lc mc
end AckermannBVASS.Inventory
