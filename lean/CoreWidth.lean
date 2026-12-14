import CompactSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Trees Dimension LinearBVASS

def BranchWidth (branch : BranchAt D d r) (s t : Nat) :=
  ∀ {q} (T : Table D (d+1) q) (bin : Rank.Binary (system T))
    (g : Dimension.Strong T) (live : Restrict.SideLeaves T)
    (cof : ∀ p, Cofinal (system T) p) (pair : ∃ p, Residue.side T p)
    (rank : Bound T r), TableSize s T →
    ∀ p, Width t ((branch T bin g live cof pair rank).form p)

theorem core_input {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → ∀ (le : d ≤ D) (o : Fin q),
      let solve := Family.solver (d := d) paths
      let U := Compact.table solve le T (Compact.name T o)
      let R := budget (max 2 D) k s
      TableSize R (Active.table solve le U) ∧ ∀ p, Width R (Strata.levels U solve le 0 p) := by
  obtain ⟨i,f⟩ := levels_width h
  obtain ⟨j,g⟩ := extension_elem
  obtain ⟨k,w⟩ := compact_elem
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,y⟩ := x.plus x
  refine ⟨i+j+k+i+l,?_⟩
  intro s d q T a le o solve U R
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) j B
  let E := budget (max 2 D) k C
  let V := budget (max 2 D) i E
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
  have z (p) : Width V (Strata.levels U solve le 0 p) := f atU le (Nat.zero_le _) p
  have vr : V+V ≤ R := by
    unfold R budget; simp only [iterate_add]
    exact Nat.le_trans (y V) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  exact ⟨(active_size solve le (atU.up (LinearBVASS.grow ..)) z).up vr,
    fun p => (z p).up (Nat.le_trans (Nat.le_add_left ..) vr)⟩

theorem core_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q r t} {T : Table D (d+1) q} (le : d+1 ≤ D)
      (branch : BranchAt D d r) (bin : Rank.Binary (system T)) (rank : Bound T r)
      (p : Fin q) (conn : Component.Connected T p)
      (fork : Nonempty (Fork (system T) (q-1) p)) (cof : Cofinal (system T) p),
      let B := budget (max 2 D) k s
      TableSize s T → BranchWidth branch B t →
      Width (2+(B+t)) (Dimension.core (Family.solver paths) le branch T bin rank p conn fork cof).form := by
  obtain ⟨k,f⟩ := core_input h
  refine ⟨k,?_⟩
  intro s d q r t T le branch bin rank p conn fork cof B a run
  obtain ⟨tab,zero⟩ := f a le p
  simp only [Dimension.core,Active.restore]
  apply Width.union [true,false] (s := B+t)
  intro i _
  cases i
  · exact (run _ _ _ _ _ _ _ tab _).up (Nat.le_add_left ..)
  exact (zero _).up (Nat.le_add_right ..)
end AckermannBVASS.Joint.Effective.Geometric
