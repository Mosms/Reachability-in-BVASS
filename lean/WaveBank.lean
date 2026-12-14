import ForkBank
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Siblings
variable {V : Table D (d+1) q} (solve : Unary.Solver D (d+1))
    (low : Lower D d 1) (bin : Binary (system V)) (rank : Bound V 1)


def carries (V : Table D (d+1) q) (p : Fin q) := !(optionsFor solve V p).isEmpty

theorem carries_spec (p : Fin q) : carries solve V p = true ↔ Internal V p := by
  rw [← options_spec solve V p]
  unfold carries
  cases optionsFor solve V p <;> simp

include low bin rank in
def startBank (p : Fin q) : WaveBank V p := by
  by_cases big : Reindex.large solve V p = true
  · by_cases inside : carries solve V p = true
    · have g := (carries_spec solve p).mp inside
      exact forkBank solve 0 g rank bin (internal_cofinal solve g big)
    exact ⟨Strata.empty D (d+1) q p,0,by simp [Strata.empty,Form.union_spec],
      fun g => False.elim (inside ((carries_spec solve p).mpr g))⟩
  have fail : Reindex.large solve V p = false := by simp [big]
  have iff := capped_correct V (Reindex.threshold V) bin rank low solve fail
  exact ⟨_,0,fun x => (iff x).mp,fun _ x h no => (no ((iff x).mpr h)).elim⟩

theorem start_cost {paths : Family.Paths D} (h : PathLimit paths)
    (hd : 2 ≤ D) (down : WidthAtLevel D low) :
    ∃ k, ∀ {s q} {V : Table D (d+1) q} (bin : Binary (system V)) (rank : Bound V 1),
      TableSize s V → ∀ p,
      let B := startBank (Family.solver paths) low bin rank p
      B.bound ≤ budget D k s ∧ Width (budget D k s) B.form := by
  obtain ⟨i,f⟩ := fork_cost h
  obtain ⟨j,g⟩ := copies_paid down hd
  refine ⟨i+j,?_⟩
  intro s q V bin rank ht p B
  unfold B startBank
  split
  · rename_i big
    split
    · rename_i inside
      have c := (carries_spec (Family.solver paths) p).mp inside
      have t := f 0 c rank bin (internal_cofinal _ c big) ht
      have inc := mono (Nat.max_le.mpr ⟨hd,Nat.le_refl D⟩) (Nat.le_add_right i j) (Nat.le_refl s)
      exact ⟨Nat.le_trans t.1 inc,t.2.up inc⟩
    exact ⟨Nat.zero_le _,empty_width p _⟩
  exact ⟨Nat.zero_le _,(g bin rank ht p).up (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))⟩

end AckermannBVASS.Joint.Effective.Geometric
