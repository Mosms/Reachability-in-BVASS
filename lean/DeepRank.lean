import RawPlan
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths
open Planar.Paths.CycleBasis Planar.Paths.IntegerBase Planar.Paths.Decorate
variable {V : OrdinaryVASS d} {i j : Fin d} {p : Fin V.states}

private theorem perm_nat (f : α→Nat) {l r : List α} (h : l.Perm r) :
    (l.map f).sum=(r.map f).sum := by induction h <;> simp_all <;> omega
private theorem perm_int (f : α→Int) {l r : List α} (h : l.Perm r) :
    (l.map f).sum=(r.map f).sum := by induction h <;> simp_all <;> omega

def loopLength (V : OrdinaryVASS d) :=
  2 * RayWords.totalBound V.states (UnaryPrune.W V) + 2

def buffer (V : OrdinaryVASS d) := loopLength V * UnaryPrune.W V

theorem compress_loop (h : Controls V i j) (path : EffectWalk V.edge p p w) :
    ∃ s u m, Plan V s p p u m ∧ wordEffect u = wordEffect w ∧ m ≤ loopLength V := by
  obtain ⟨t,eq⟩ := send path i j
  have pos : 0 < V.states * UnaryPrune.W V :=
    Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt) (by unfold UnaryPrune.W; omega)
  obtain ⟨cert⟩ := MultiLoops.prepare t _ (physical h) pos (shadow_bound V i j)
  obtain ⟨r,sp,pr⟩ := decorate cert.fixed cert.stars (fun e m => (cert.lawful e m).1)
  obtain ⟨u,m,plan,balance,short⟩ := rawPlan (s := cert.signs) r
    (fun e g => (cert.lawful e (pr.mem_iff.mp g)).2.2)
  refine ⟨_,_,_,plan,exact_view h plan.walk path ?_,?_⟩
  · have netEq := cert.net
    rw [entries_total,eq,view_sum] at netEq
    have costEq (f) : insertionCost f r.stars = insertionCost f cert.stars := perm_int _ pr
    rw [balance,net,sp,costEq,costEq,netEq]
  · have lenEq : MultiLoops.starLength r.stars = MultiLoops.starLength cert.stars := perm_nat _ pr
    rw [cost,sp,lenEq,pr.length_eq] at short
    have := cert.number
    have := cert.written
    unfold loopLength
    omega

theorem deep (rank : Rank V 2) (live : Effective.active V) (j : Fin d)
    (path : Path V.graph p x p y) (left : ∀ i, buffer V ≤ x i) (right : ∀ i, buffer V ≤ y i) :
    Real V p p (intVec x) (intVec y) (loopLength V) := by
  obtain ⟨i,h⟩ := coordinates rank live j
  obtain ⟨w,t,r⟩ := V.path_executes_iff.mp path
  obtain ⟨s,u,m,plan,balance,short⟩ := compress_loop h t
  apply Real.up _ short
  apply plan.real (by rw [balance]; exact r.output)
  intro l
  have le : m*UnaryPrune.W V ≤ buffer V := Nat.mul_le_mul_right _ short
  split
  · exact Int.ofNat_le.mpr (Nat.le_trans le (left l))
  exact Int.ofNat_le.mpr (Nat.le_trans le (right l))
end AckermannBVASS.Joint.PlaneRank
