import MeasureTable
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

open Siblings
variable {V : Table D (d+1) q} (solve : Unary.Solver D (d+1))
    (low : Lower D d 1) (bin : Binary (system V)) (rank : Bound V 1)


def ScaleOK (D k : Nat) := ∀ {s d q} {T : Table D d q}, TableSize s T →
  Binary (system T) → Rich T s (budget D k s)

theorem scale_exists (hd : 2 ≤ D) : ∃ k, ScaleOK D k := by
  obtain ⟨k,h⟩ := rich_cost (Scheme.paths (clockPaths D)) (via_limit D)
  rw [Nat.max_eq_right hd] at h
  exact ⟨k,h⟩

def demandTop (D k W : Nat) := waveDemand W (budget D k (waveInput W))
def treeTop (D k W : Nat) := budget D k (demandTop D k W)

def initialSet (V : Table D d q) (B : ∀ p, WaveBank V p) (R : Nat) : Sets D d q :=
  fun p => Form.union [true,false] fun b => if b then (B p).form else Height.roots V R p

def remainder (B : ∀ p, WaveBank T p) :=
  box q d (((List.finRange q).map fun p => (B p).bound).sum)

theorem initial_cut (B : ∀ p, WaveBank T p) (R : Nat) :
    Cut T (initialSet T B R) (remainder B) := by
  intro p x inside hx no
  apply (box_mem _).mpr
  intro j
  have f : ¬ (B p).form.atVec x :=
    fun g => no ((Form.union_spec ..).mpr ⟨true,by simp,g⟩)
  exact Nat.le_trans ((B p).rest inside x hx f j)
    (summand (List.mem_map.mpr ⟨p,List.mem_finRange _,rfl⟩))

theorem initial_wave (B : ∀ p, WaveBank T p) (ht : TableSize W T) (i : Fin d)
    (ok : ScaleOK D k) (rank : Bound T 1) (bin : Binary (system T)) :
    WaveData T (initialSet T B (treeTop D k W)) W (waveAmp W (treeTop D k W)) := by
  have ws : W ≤ waveInput W := by unfold waveInput; omega
  have sd : waveInput W ≤ demandTop D k W := Nat.le_add_left ..
  apply rich_wave ht i rank _ (ok (ht.up ws) bin)
    (ok (ht.up (Nat.le_trans ws sd)) bin)
    (mono (Nat.le_refl _) (Nat.le_refl _) sd) (LinearBVASS.grow ..)
  · intro p x hx
    exact (Form.union_spec ..).mpr ⟨false,by simp,hx⟩
  intro p x hx
  obtain ⟨b,_,h⟩ := (Form.union_spec ..).mp hx
  cases b with
  | true => exact (B p).safe x h
  | false =>
    obtain ⟨t,m,u,_⟩ := (Height.roots_spec ..).mp h
    exact ⟨t,m,u⟩

def waveSolve (ok : ScaleOK D k) (le : d+1 ≤ D) (solver : Unary.Solver D (d+1))
    (down : Lower D d 1) : Lower D (d+1) 1 := by
  intro q T bin rank
  let B := startBank solver down bin rank
  let W := tableCost T
  let R := treeTop D k W
  exact ⟨waves T (initialSet T B R) W (waveAmp W R) le (q*((remainder B).length+1)),
    wave_complete (initial_wave B (cost_table T) 0 ok rank bin) bin (initial_cut B R)⟩

end AckermannBVASS.Joint.Effective.Geometric
