import Branch
import AckermannBVASS.Machine
import AckermannBVASS.PruningBound

open AckermannBVASS BoundedOne.Turing
private theorem Nat.le.trans {x y z : Nat} (h : x ≤ y) (g : y ≤ z) : x ≤ z := Nat.le_trans h g
namespace LinearBVASS

def budget (i a x : Nat) := iterate (F i) a x

theorem mono {i j a b x y : Nat} (ij : i ≤ j) (ab : a ≤ b) (xy : x ≤ y) :
    budget i a x ≤ budget j b y := by
  apply Nat.le_trans _ (iterate_mono_count _ (F_ge_succ j) ab y)
  clear ab
  induction a generalizing x y with
  | zero => exact xy
  | succ a ih => exact ih ((F_arg_mono _ xy).trans (F_level_mono ij _))

theorem grow (i a x : Nat) : x ≤ budget i a x :=
  (Nat.le_add_right ..).trans (iterate_ge_add _ (F_ge_succ i) a x)

theorem collapse (i a x : Nat) : budget i ((x+1)*a) x ≤ budget (i+1) a x := by
  induction a with
  | zero => simp [budget]
  | succ a h =>
    unfold budget at *
    rw [Nat.mul_succ, iterate_add, iterate_succ_right (F (i+1)) a]
    exact mono (Nat.le_refl i) (Nat.succ_le_succ (grow (i+1) a x)) h

/-- A branch of the path search, grouped into constant leading-count blocks. -/
inductive Blocks (a : Nat) : Nat → Nat → Nat → Prop
  | leaf : y ≤ budget 2 a x → Blocks a 0 x y
  | split (v : Nat → Nat) : n ≤ v 0 + 1 →
      (∀ j < n, Blocks a m (v j) (v (j+1))) → Blocks a (m+1) (v 0) (v n)

theorem many {v : Nat → Nat} {n i a : Nat}
    (h : ∀ j < n, v (j+1) ≤ budget i a (v j)) :
    v n ≤ budget i (n*a) (v 0) := by
  induction n with
  | zero => simp [budget]
  | succ n ih =>
    unfold budget
    rw [Nat.succ_mul, iterate_add]
    exact (h n (by omega)).trans (mono (Nat.le_refl i) (Nat.le_refl a)
      (ih (fun j hj => h j (by omega))))

theorem Blocks.bound (h : Blocks a m x y) : y ≤ budget (2+m) a x := by
  induction h with
  | leaf h => exact h
  | split v hn _ ih =>
    exact (many ih).trans ((mono (Nat.le_refl _) (Nat.mul_le_mul_right a hn)
      (Nat.le_refl _)).trans (collapse ..))

theorem pathIndex (h : Blocks a (R-2) x y) : y ≤ budget (max 2 R) a x := by
  simpa only [show 2+(R-2) = max 2 R by omega] using h.bound

/-- A stage at rank r has a preparation and a sequence of local steps
    or calls. Rank zero and one are paid directly at level D. -/
inductive Work (D a b : Nat) : Nat → Nat → Nat → Prop
  | terminal : r ≤ 1 → y ≤ budget D a x → Work D a b r x y
  | stage (v : Nat → Nat) : 2 ≤ r → b ≤ x →
      v 0 ≤ budget D b x → n*a ≤ budget D b x →
      (p : Nat → Nat) → (∀ j < n, p j < r) →
      (∀ j < n, Work D a b (p j) (v j) (v (j+1))) →
      Work D a b r x (v n)

def idx (D r : Nat) := D + (r-2)

theorem Work.bound {D a b r x y : Nat} (ha : 2 ≤ a)
    (w : Work D a b r x y) :
    if r ≤ 1 then y ≤ budget D a x else
      y ≤ F (idx D r + 1) (budget (idx D r) b x) ∧
      y ≤ budget (idx D r + 1) 2 x := by
  induction w with
  | terminal hr h => simpa [hr] using h
  | @stage r x n v hr hb init len p lt steps ih =>
    rw [ite_eq_right (by omega)]
    let i := idx D r
    have di : D ≤ i := by unfold i idx; omega
    have step : ∀ j < n, v (j+1) ≤ budget i a (v j) := by
      intro j hj
      have h := ih j hj
      have hp := lt j hj
      split at h
      · exact h.trans (mono di (Nat.le_refl _) (Nat.le_refl _))
      · exact h.2.trans (mono (by unfold i idx; omega) ha (Nat.le_refl _))
    have pad := mono di (Nat.le_refl b) (Nat.le_refl x)
    have top : v n ≤ F (i+1) (budget i b x) :=
      (many step).trans (mono (Nat.le_refl i) (by have := len.trans pad; omega :
        n*a ≤ budget i b x + 1) (init.trans pad))
    have small : budget i b x ≤ F (i+1) x :=
      mono (Nat.le_refl i) (by omega : b ≤ x+1) (Nat.le_refl x)
    exact ⟨top,top.trans (F_arg_mono _ small)⟩

/-- Canonical lower-level padding by a fixed iterate. -/
def InFWithIteratedPadding (i : Nat) (L : Language) : Prop :=
  ∃ k, TimeBound L (fun n => F i (budget (i-1) k n))

def FixedDimensionReachabilityBound := ∀ d : Nat, 2 ≤ d → InFWithIteratedPadding (2*d-1) (Encoding.language (some d))

/-- The decision procedure must be a single finite machine for each d,
    correct on all words, including malformed ones. -/
structure Implementation (d : Nat) where
  machine : Machine
  a : Nat
  b : Nat
  c : Nat
  minCost : 2 ≤ a
  run : ∀ w : List Bool, ∃ t answer s y,
    result machine w t = some answer ∧ (answer = true ↔ Encoding.language (some d) w) ∧
    s ≤ budget d c w.length ∧ Work d a b d s y ∧ t ≤ y

theorem reachability_bound_of_implementation {d : Nat} (hd : 2 ≤ d) (P : Implementation d) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := by
  refine ⟨P.c+P.b,P.machine,fun w => ?_⟩
  obtain ⟨t,ans,s,y,ok,h,init,trace,le⟩ := P.run w
  refine ⟨t,ans,?_,ok,h⟩
  have bound := trace.bound P.minCost
  rw [ite_eq_right (by omega)] at bound
  have step := le.trans bound.1
  rw [show idx d d + 1 = 2*d-1 by unfold idx; omega] at step
  apply step.trans
  apply F_arg_mono
  unfold budget
  rw [iterate_add]
  exact mono (by unfold idx; omega) (Nat.le_refl _) (init.trans
    (mono (by omega) (Nat.le_refl _) (Nat.le_refl _)))

theorem reachability_bound_of_implementations (build : ∀ d, 2 ≤ d → Nonempty (Implementation d)) : FixedDimensionReachabilityBound := by
  intro d hd
  obtain ⟨P⟩ := build d hd
  exact reachability_bound_of_implementation hd P

end LinearBVASS
