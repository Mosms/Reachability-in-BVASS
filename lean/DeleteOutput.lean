import DeleteInput
namespace AckermannBVASS.Joint.Effective.Geometric
open Scheme Rows Trees Relations Restore LinearBVASS

def ReducedWidth (low : Reindex.Engine D d) (s t : Nat) :=
  ∀ {q} (T : Table D d q) (bin : Rank.Binary (system T)), TableSize s T →
    ∀ p, Width t ((low T bin).form p)

def insertSize (s : Nat) := s+(s+1*2+1+s)+1+mergeSize (s+1) 1+1
def deleteSize (s : Nat) := s+1+insertSize s

theorem insert_width (j : Fin (d+1)) (l : d ≤ s) (a : D ≤ s)
    (u : v ≤ s) {F : Form D d} (h : Width s F) :
    Width (insertSize s) (Restore.insert j v F) := by
  unfold Restore.insert
  have z : Sized 1 (Presburger.all ([] : List (Presburger (d+1)))) :=
    ⟨Nat.le_refl _,Nat.zero_le _,fun _ => Nat.zero_le _⟩
  apply (h.join (point_size _ (Joint.norm_upper _ (fun _ => u))) z _).up
  unfold insertSize mergeSize; width_mono

theorem deleted_width {T : Table D (d+1) q} (a : TableSize s T)
    (bin : Rank.Binary (system T)) (j : Fin (d+1)) (u : H ≤ s)
    (all : ∀ p x, Reach (system T) p x → x j ≤ H) {low : Reindex.Engine D d}
    (run : ReducedWidth low (copySize s) t) (p : Fin q) :
    Width (deleteSize (s+t)) ((Store.delete low T bin j H all).form p) := by
  let L := (List.finRange q).flatMap fun p => (List.finRange (H+1)).map (Prod.mk p)
  have l : L.length+1 ≤ s*(s+1)+1 := by
    apply Nat.succ_le_succ
    apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := H+1) ?_)
    · rw [List.length_finRange]; exact Nat.mul_le_mul a.states (Nat.succ_le_succ u)
    intro r; simp [List.length_map,List.length_finRange]
  have out := run _ (Reindex.binary _ _ (Arity.number L) (projected_binary T bin j H))
    (copy_table a j u _ l)
  let A := Reindex.lower low (projectRules j H (labelsOf T))
    (projectRules_dim (dim T) j H) (projected_binary T bin j H)
  change Width _ (Form.union (List.finRange (H+1)) fun v => Restore.insert j v.val (A.form (p,v)))
  apply Width.up (Width.union _ _ (s := insertSize (s+t)) ?_)
  · rw [List.length_finRange]; unfold deleteSize; omega
  intro v _
  exact insert_width j (Nat.le_trans (Nat.le_of_succ_le a.dim) (Nat.le_add_right ..))
    (Nat.le_trans a.ambient (Nat.le_add_right ..)) (by omega)
    ((out (Arity.number L (p,v))).up (Nat.le_add_left ..))

def failureSize (s : Nat) := 2+((s+deleteSize s)+(s+deleteSize s))

theorem failure_elem : Elementary id failureSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold failureSize deleteSize insertSize mergeSize; elem_nat

theorem resolve_size {T : Table D (d+1) q} (a : TableSize s T) (solve : Unary.Solver D (d+1))
    (sel : Fin n → Fin (d+1)) (b : Vec n) (l : n ≤ s) (u : H ≤ s)
    {E : Sets D (d+1) q} (e : ∀ p, Width s (E p)) (eligible clear : Fin q → Vec n → Bool)
    (M : List (Mark q n)) {low : Reindex.Engine D d} (j : Fin n)
    (run : ReducedWidth low (copySize (compiledSize s)) t) (p : Fin q) :
    Width (failureSize (compiledSize s+t))
      (Store.resolve solve sel T b H E eligible clear M low j p) := by
  let f := Store.filterAt solve sel T b H E eligible clear M
  have g := compiled_size a sel l f u e
  have inc : s ≤ compiledSize s := by unfold compiledSize; omega
  have w := deleted_width g (Store.binary _ E sel T) (sel j) (Nat.le_trans u inc)
    (Store.bounded_projection H f sel T E j) run
  let R := compiledSize s+t
  have sr : s ≤ R := Nat.le_trans inc (Nat.le_add_right ..)
  exact answer_size f (fun p => (e p).up (Nat.le_trans sr (Nat.le_add_right ..)))
    (Nat.le_trans g.states (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..)))
    (fun i => (w i).up (Nat.le_add_left ..)) p
end AckermannBVASS.Joint.Effective.Geometric
