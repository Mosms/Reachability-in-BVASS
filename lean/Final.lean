import LinearBVASS
import Catalogue

namespace LinearBVASS
open AckermannBVASS BoundedOne.Turing

/-- A partition of the step indices into intervals. Resources are absolute
    upper bounds on elapsed steps, including the cost of earlier calls. -/
inductive Schedule (D a b : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | localStep : r ≤ 1 → i ≤ x → i ≤ j → j ≤ y → y ≤ budget D a x →
      Schedule D a b r i j x y
  | call (v t : Nat → Nat) (rank : Nat → Nat) :
      2 ≤ r → b ≤ x → t 0 ≤ x → v 0 ≤ budget D b x → n*a ≤ budget D b x →
      (∀ k < n, rank k < r) →
      (∀ k < n, Schedule D a b (rank k) (t k) (t (k+1)) (v k) (v (k+1))) →
      t 0 ≤ v 0 → Schedule D a b r (t 0) (t n) x (v n)

theorem Schedule.account
    (h : Schedule D a b r i j x y) :
    i ≤ j ∧ j ≤ y ∧ Work D a b r x y := by
  induction h with
  | localStep small _ ij jy bound => exact ⟨ij,jy,.terminal small bound⟩
  | @call r x n v t p hr hb _ init len lt _ start ih =>
    have aux (l : Nat) (le : l ≤ n) : t 0 ≤ t l ∧ t l ≤ v l := by
      induction l with
      | zero => exact ⟨Nat.le_refl _,start⟩
      | succ l step =>
        have h := ih l le
        exact ⟨Nat.le_trans (step (by omega)).1 h.1,h.2.1⟩
    exact ⟨(aux n (Nat.le_refl _)).1,(aux n (Nat.le_refl _)).2,
      .stage v hr hb init len p lt (fun k hk => (ih k hk).2.2)⟩

/-- Exact simulation requirement on all input words. -/
structure Simulation (alg : Pipeline.Algorithms d) where
  machine : Machine
  a : Nat
  b : Nat
  c : Nat
  minCost : 2 ≤ a
  halts : ∀ w : List Bool, ∃ j x y,
    instruction machine w (run machine w j) = .halt (Pipeline.run alg w) ∧
    x ≤ budget d c w.length ∧ Schedule d a b d 0 j x y

def Simulation.implementation {alg : Pipeline.Algorithms d} (sim : Simulation alg) :
    Implementation d where
  machine := sim.machine
  a := sim.a
  b := sim.b
  c := sim.c
  minCost := sim.minCost
  run w := by
    obtain ⟨j,x,y,stop,init,h⟩ := sim.halts w
    exact ⟨j,Pipeline.run alg w,x,y,by simp [result,stop],Pipeline.correct alg w,init,
      h.account.2.2,h.account.2.1⟩

theorem component_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d)
    (branch : Component.CoreSolver d)
    (sim : Simulation (Component.pipeline paths branch)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  reachability_bound_of_implementation hd sim.implementation

theorem interior_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d) (build : Batch.Build d)
    (sim : Simulation (Component.pipeline paths (Batch.core build))) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  component_bound_of_simulation hd paths (Batch.core build) sim

theorem catalogue_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d) (make : Marks.Construct d)
    (sim : Simulation (Component.pipeline paths (Batch.core (Marks.build make)))) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  interior_bound_of_simulation hd paths (Marks.build make) sim

end LinearBVASS
