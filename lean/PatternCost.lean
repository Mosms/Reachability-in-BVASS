import PlanCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable Batch
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

variable {g : Guide T}

theorem pattern_size {paths : Family.Paths D} (len : (bundles R paths).length ≤ s)
    (each : ∀ B ∈ bundles R paths, PlanSize t (Executable.plan g R B)) :
    PatternSize (s*t+s+t) (Executable.pattern paths g R) := by
  constructor
  · exact Nat.le_trans (PlaneRank.sum_map _ _ (n := t) (fun B m => (each B m).height))
      (Nat.le_trans (Nat.mul_le_mul_right _ len) (by omega))
  intro k le Z small safe
  constructor
  · unfold Executable.pattern
    dsimp only
    rw [List.length_map,List.length_attach]; omega
  intro e m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
  have fit : (Executable.plan g R a.val).height ≤ k :=
    Nat.le_trans (summand (List.mem_map.mpr ⟨a.val,a.property,rfl⟩)) le
  obtain ⟨b,c⟩ := (each _ a.property).fields k fit Z small safe
  exact ⟨Nat.le_trans b (by omega),Nat.le_trans c (by omega)⟩

set_option maxHeartbeats 600000 in
theorem pattern_budget {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    {paths : Family.Paths D} (y : PathLimit paths) :
    PatternBudget P (Executable.make paths) := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,g⟩ := network_cost h
  obtain ⟨k,a⟩ := dual_size
  obtain ⟨l,t⟩ := depth_budget h
  obtain ⟨m,v⟩ := bundle_cost y
  obtain ⟨n,w⟩ := plan_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨b,sm⟩ := x.plus x
  obtain ⟨c,fin⟩ := ((x.times x).plus x).plus x
  let J := i+j+b
  refine ⟨J+k+l+m+n+c,?_⟩
  intro s d q r le T st o ht seeded ps solve bin live rank side cof G N C A ma p R small
  let X := budget (max 2 D) J s
  let Y := budget (max 2 D) (J+k) s
  let U := budget (max 2 D) (J+k+l) s
  let V := budget (max 2 D) (J+k+l+m) s
  let W := budget (max 2 D) (J+k+l+m+n) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have yu : Y ≤ U := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have uv : U ≤ V := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have vw : V ≤ W := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have inc (a) (le : a ≤ J) : budget (max 2 D) a s ≤ X :=
    mono (Nat.le_refl _) le (Nat.le_refl _)
  have sum : norm (add R.base R.step) ≤ X := Nat.le_trans small.sum (Nat.le_trans (sm s)
    (mono (Nat.le_max_left ..) (by unfold J; omega) (Nat.le_refl _)))
  obtain ⟨_,size,mag,_⟩ := f st o p ht
  have ix := inc i (by unfold J; omega)
  have mx := Nat.le_trans size ix
  have ax (i j) := Nat.le_trans (mag i j) ix
  have dual := (a (Nat.le_trans ht.dim sx) mx ax).up
    (show budget 2 k X ≤ Y from Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl X)))
  have sy := Nat.le_trans sx xy
  have depth := t st o side cof G.gen (ht.up sy) dual bin live rank G.tour R (small.up sy)
  have xu := Nat.le_trans xy yu
  have su := Nat.le_trans sx xu
  have base (z) := Nat.le_trans (g st o side cof G.gen ht p z)
    (Nat.le_trans (inc j (by unfold J; omega)) xu)
  obtain ⟨len,ok⟩ := v (R := R) (ht.up su) (Nat.le_trans mx xu)
    (fun i j => Nat.le_trans (ax i j) xu) base (dual.up yu) (Nat.le_trans sum xu)
    (Nat.le_trans depth (subsequent l (Nat.le_refl Y)))
  have sv := Nat.le_trans su uv
  have mv : budget (max 2 D) m U ≤ V := subsequent m (Nat.le_refl U)
  have use (B) (mem : B ∈ bundles R paths) :=
    w st o p (ht.up sv) seeded C A (ma.up sv) R (small.up sv) B
      ⟨Nat.le_trans (ok B mem).len mv,(ok B mem).fields.up mv⟩
  apply PatternSize.up (pattern_size (Nat.le_trans len mv) use)
  have nw : budget (max 2 D) n V ≤ W := subsequent n (Nat.le_refl V)
  exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul vw nw) vw) nw)
    (Nat.le_trans (fin W) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl W))))

theorem high_rank (D : Nat) :
    SeededJobs (clockPaths D) (Executable.make (pathsWithClock D)) :=
  jobs_budget (via_limit D) (pattern_budget (via_limit D) (direct D))

theorem root_width (hd : 2 ≤ D) (base : FirstRank (clockPaths D) (seededSteps D)) :
    ∃ k, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D-1) (budget (2*D-2) k s))
        ((seededEngine D D (Nat.le_refl _) T bin).form p) :=
  seeded_width hd base (high_rank D)
end AckermannBVASS.Joint.Effective.Geometric
