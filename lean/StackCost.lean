import BoundedOne.Complexity.TuringStacks
import Executable
import RankCost
namespace LinearBVASS
open AckermannBVASS BoundedOne.TuringStacks

theorem afterTop (i c n : Nat) :
    budget i c (F (i+1) n) ≤ F (i+1) (budget i c n) := by
  change iterate (F i) c (iterate (F i) (n+1) n) ≤
    iterate (F i) (budget i c n+1) (budget i c n)
  rw [← iterate_add, Nat.add_comm (n+1), iterate_add]
  exact iterate_mono_count _ (F_ge_succ _) (Nat.succ_le_succ (grow ..)) _

theorem twice (h : 1 ≤ i) (n : Nat) : 2*n ≤ budget i 1 n :=
  Nat.le_trans (Nat.le_trans (Nat.le_succ _) (F_ge_twice 0 n)) (F_level_mono h n)

/-- The stack program can have fixed lower-level work after the main call. -/
structure StackRun (d : Nat) where
  code : Program
  a : Nat
  b : Nat
  c : Nat
  post : Nat
  ha : 2 ≤ a
  run : ∀ w : List Bool, ∃ t x y,
    instruction code w (execute code w t) = .halt (decideWord d w) ∧
    x ≤ budget d c w.length ∧ Work d a b d x y ∧ t ≤ budget d post y

theorem reachability_bound_of_stack_run (hd : 2 ≤ d) (p : StackRun d) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := by
  let i := idx d d
  have di : d ≤ i := by unfold i idx; omega
  rw [show 2*d-1 = i+1 by unfold i idx; omega]
  refine ⟨p.c+p.b+(p.post+1),compile p.code,fun w => ?_⟩
  obtain ⟨t,x,y,h,init,work,le⟩ := p.run w
  refine ⟨2*t,decideWord d w,?_,result_compiled _ _ _ _ h,decideWord_correct ..⟩
  have main := work.bound p.ha
  rw [ite_eq_right (by omega)] at main
  have first : budget i p.b x ≤ budget i (p.c+p.b) w.length := by
    unfold budget
    rw [iterate_add]
    exact mono (Nat.le_refl i) (Nat.le_refl _) (Nat.le_trans init (mono di (Nat.le_refl _) (Nat.le_refl _)))
  have finish : 2*t ≤ budget i (p.post+1) y := by
    unfold budget
    rw [iterate_add]
    exact Nat.le_trans (twice (i := i) (by omega) t)
      (mono (Nat.le_refl i) (Nat.le_refl _) (Nat.le_trans le (mono di (Nat.le_refl _) (Nat.le_refl _))))
  have final := Nat.le_trans finish (mono (Nat.le_refl i) (Nat.le_refl _)
    (Nat.le_trans main.1 (F_arg_mono (i+1) first)))
  rw [Nat.add_sub_cancel]
  dsimp only [budget]
  rw [iterate_add]
  exact Nat.le_trans final (afterTop ..)

end LinearBVASS
