import StrataWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

variable {T : Table D d q}

theorem leaf_table {U : Table D d q} (a : TableSize s T) (sub : U ⊆ T)
    (len : U.length ≤ s) {F : Sets D d q} (h : ∀ p, Width s (F p))
    (L : List (Fin q)) (l : L.length ≤ s) :
    TableSize (s+s) (U ++ L.map (Component.leaf F)) := by
  have big : s ≤ s+s := Nat.le_add_left ..
  have t := a.up big
  refine ⟨t.dim,t.ambient,t.states,by rw [List.length_append,List.length_map]; exact Nat.add_le_add len l,
    ?_,?_,?_⟩
  · intro z m
    rcases List.mem_append.mp m with u | u
    · exact t.arity z (sub u)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    exact Nat.zero_le _
  · intro z m
    rcases List.mem_append.mp m with u | u
    · exact t.updates z (sub u)
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp u
    exact fun _ => Nat.zero_le _
  intro z m
  rcases List.mem_append.mp m with u | u
  · exact t.labels z (sub u)
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp u
  exact (h p).up big

theorem component_size (solve : Unary.Solver D d) (a : TableSize s T)
    {F : Sets D d q} (h : ∀ p, Width s (F p)) (p : Fin q) :
    TableSize (s+s) (Component.component solve T p F) :=
  leaf_table a (fun _ m => (List.mem_filter.mp m).1)
    (Nat.le_trans (List.length_filter_le ..) a.rows) h _
    (Nat.le_trans (List.length_filter_le ..) (Nat.le_trans (Component.size ..) a.states))

theorem active_size (solve : Unary.Solver D d) (le : d ≤ D) (a : TableSize s T)
    (h : ∀ p, Width s (Strata.levels T solve le 0 p)) :
    TableSize (s+s) (Active.table solve le T) := by
  apply leaf_table a (fun _ m => (List.mem_filter.mp m).1)
    (Nat.le_trans (List.length_filter_le ..) a.rows) h
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_finRange]; exact a.states

def localSize (s : Nat) := 1+s+s*(s*(s+s))
def compactSize (s : Nat) := 2+s+3*(s+1)^2*(s*localSize s)

theorem compact_elem : Elementary id compactSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold compactSize localSize; elem_nat

theorem local_size {solve : Unary.Solver D d} {le : d ≤ D} (a : TableSize s T)
    (ext : UnaryRows s (Compact.lifted solve le T))
    (first : ∀ p, Width s (Strata.levels T solve le 1 p)) (f : Fin m → Fin q)
    (L : List (Fin m)) (p : Fin m) :
    let A := Compact.localRows solve le T f L p
    A.length ≤ localSize s ∧ ∀ z ∈ A, (∀ j, (z.1 j).natAbs ≤ s) ∧ Width s z.2 := by
  intro A
  unfold A Compact.localRows
  split
  · refine ⟨show 1 ≤ localSize s by unfold localSize; omega,?_⟩
    intro z mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨fun _ => Nat.zero_le _,first _⟩
  · constructor
    · rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans ext.len (Nat.le_add_left ..))
    intro z mem
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
    have u := (List.mem_filter.mp h).1
    exact ⟨ext.update t u,ext.label t u⟩
  constructor
  · rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_trans a.rows (by unfold localSize; omega))
  intro z mem
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp mem
  have u := (List.mem_filter.mp h).1
  exact ⟨a.updates t u,a.labels t u⟩

theorem compact_size {solve : Unary.Solver D d} {le : d ≤ D} (a : TableSize s T)
    (ext : UnaryRows s (Compact.lifted solve le T))
    (first : ∀ p, Width s (Strata.levels T solve le 1 p)) (o : Fin q) :
    TableSize (compactSize s) (Compact.table solve le T (Compact.name T o)) := by
  let f := Compact.name T o
  have m : (Compact.states T o).length ≤ s := by
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]; exact a.states
  have len := Nat.le_trans (choices_count _) (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.succ_le_succ m) 2))
  have row (z) (mem : z ∈ Compact.table solve le T f) :
      z.1.children.length ≤ 2 ∧ (∀ j, (z.1.update j).natAbs ≤ s) ∧ Width s z.2 := by
    obtain ⟨L,h,t⟩ := List.mem_flatMap.mp mem
    obtain ⟨p,_,w⟩ := List.mem_flatMap.mp t
    obtain ⟨u,g,rfl⟩ := List.mem_map.mp w
    exact ⟨(Store.choices_spec L).mp h,(local_size a ext first f L p).2 u g⟩
  have big : s ≤ compactSize s := by unfold compactSize; omega
  refine ⟨Nat.le_trans a.dim big,Nat.le_trans a.ambient big,Nat.le_trans m big,?_,
    fun z h => Nat.le_trans (row z h).1 (by unfold compactSize; omega),
    fun z h j => Nat.le_trans ((row z h).2.1 j) big,fun z h => (row z h).2.2.up big⟩
  apply Nat.le_trans _ (Nat.le_add_left ..)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply PlaneRank.flat_bound
  intro L
  apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := localSize s) ?_)
  · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ m
  intro p
  rw [List.length_map]
  exact (local_size a ext first f L p).1
end AckermannBVASS.Joint.Effective.Geometric
