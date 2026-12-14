import ReachabilityBoxBound
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks LinearBVASS
open Planar.Time Planar.Time.RoutineNetwork Planar.Time.NetworkMachine Planar.Time.WordTime
open BoundedOne.Turing

/-- Unary output occupies cells 1 through p(n) of a designated work tape. -/
def ComputesUnaryLength (p cost : Nat → Nat) : Prop :=
  ∃ M : Machine, ∃ j : Fin M.tapes, ∀ w, ∃ t, t ≤ cost w.length ∧
    result M w t = some true ∧ (run M w t).head j = p w.length ∧
    ∀ i, (run M w t).tape j (i+1) ≠ M.blank ↔ i < p w.length

def InF (i : Nat) (L : Language) :=
  ∃ p : Nat → Nat, (∃ j k, j < i ∧ ComputesUnaryLength p (budget j k)) ∧
    TimeBound L (fun n => F i (p n))

theorem computes_unary_budget (hd : 2 ≤ D) (k : Nat) :
    ∃ b, ComputesUnaryLength (budget (2*D-2) k) (budget (2*D-2) b) := by
  obtain ⟨A⟩ := allocate (D := D) (Nat.le_refl _)
  let loader := reader A.out A.input
  let c := fixedCalls (clock A.out A.tmp A.more) k
  let accept : Test (2*D-2+4) := fun _ => true
  let N := pipeline loader c accept
  let a := 1+3*A.more.length
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have cost : Elementary id (fun s => 2*(s+1+factor c*(a*s+1)+3)) := by elem_nat
  obtain ⟨b,g⟩ := cost
  refine ⟨k+b,machine loader c accept,Fin.castAdd (2*D-2+4) A.out,?_⟩
  intro w
  have h := List.nodup_cons.mp A.distinct
  have ne : A.out ≠ A.input := by
    intro e
    exact h.1 (by rw [← e]; exact List.mem_cons_self)
  have fresh (j) (u : j ∈ A.tmp::A.count::A.more) : preload A.input w j = [] := by
    have ne : j ≠ A.input := by rintro rfl; exact h.1 (List.mem_cons_of_mem _ u)
    simp [preload,put,ne]
  have sub : (A.out::A.tmp::A.more).Nodup :=
    h.2.sublist (.cons_cons _ (.cons_cons _ (.cons _ (.refl _))))
  obtain ⟨n,r,lim⟩ := fixed_time (clock_time sub) k (preload A.input w)
    ⟨fresh _ List.mem_cons_self,fun j m => fresh j (by simp [m])⟩ w.length
  let s := budget (2*D-2) k w.length
  let t := set (preload A.input w) A.out s
  rw [A.len] at r
  have bound : n ≤ a*s := by
    have eq : iterate (F A.more.length) k w.length = s := by rw [A.len]; rfl
    rw [eq] at lim; exact Nat.le_trans (Nat.le_add_right ..) lim
  have bodyRun : Run c (afterRead A.out A.input w).stack n t := r
  obtain ⟨v,bd,body⟩ := block_time bodyRun w (Nat.le_refl _)
  have last : Complete N (observe w) (act w) (2:Fin 3) ⟨w.length+1,t⟩ [1] 0 true ⟨w.length+1,t⟩ :=
    .last (guard_time accept (Nat.le_refl _) t) rfl
  have mid : Complete N (observe w) (act w) (1:Fin 3) (afterRead A.out A.input w) [v,1] 1 true ⟨w.length+1,t⟩ :=
    .hop body rfl last
  have done : Complete N (observe w) (act w) (0:Fin 3) (NetworkMachine.empty _ _) [w.length+1,v,1] 2 true ⟨w.length+1,t⟩ :=
    .hop (load_time ne w) rfl mid
  refine ⟨_,?_,NetworkMachine.time N 0 w _ done,?_⟩
  · unfold budget; rw [iterate_add]
    apply Nat.le_trans _ (Nat.le_trans (g s) (mono (show 2 ≤ 2*D-2 by omega) (Nat.le_refl _) (Nat.le_refl _)))
    have l : w.length ≤ s := LinearBVASS.grow ..
    have pm : factor c * (n+1) ≤ factor c * (a*s+1) := Nat.mul_le_mul_left (factor c) (Nat.succ_le_succ bound)
    simp only [List.sum_cons,List.sum_nil]; omega
  constructor
  · have e := compiled_head (program N 0) w ([w.length+1,v,1].sum+2) A.out
    rw [stack_eq_of_complete _ _ _ _ done] at e
    exact e.trans (by change (t A.out).length = s; simp [t,set,unary])
  intro i
  have e := compiled_cell (program N 0) w ([w.length+1,v,1].sum+2) A.out (i+1)
  rw [stack_eq_of_complete _ _ _ _ done] at e
  change (run (TuringStacks.compile (program N 0)) w (2 * ([w.length+1,v,1].sum+2))).tape
    (Fin.castAdd (program N 0).stacks A.out) (i+1) ≠ (TuringStacks.compile (program N 0)).blank ↔ i < s
  rw [e]
  change contents (t A.out) (i+1) ≠ 0 ↔ i < s
  have len : (t A.out).length = s := by simp [t,set,unary]
  rw [← len]
  by_cases h : i < (t A.out).length
  · rw [contents_index _ i h]
    exact iff_of_true (Fin.succ_ne_zero _) h
  rw [contents_blank _ (by omega)]
  simp [h]

theorem bvass_reachability_in_F_two_d_minus_one (d : Nat) (hd : 2 ≤ d) :
    InF (2*d-1) (Encoding.language (some d)) := by
  obtain ⟨k,h⟩ := bvass_reachability_with_iterated_padding d hd
  rw [show 2*d-1-1 = 2*d-2 by omega] at h
  obtain ⟨b,c⟩ := computes_unary_budget hd k
  exact ⟨budget (2*d-2) k,⟨2*d-2,b,by omega,c⟩,h⟩

end AckermannBVASS.ClockTM
