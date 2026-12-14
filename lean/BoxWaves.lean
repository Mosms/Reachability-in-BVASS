import BoxRankSolve
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

open Spine Invariant Scheme
variable {T : Table D d q} {P : Fin q → Vec d → Prop} {U : Unary.Input D d q}

theorem Cut.guards {F : Form D m} {L : List (Guess D d q)} {x : Vec m}
    (h : Cut B B (guardList F L) x) :
    Cut B B F x ∧ ∀ g ∈ L, Cut B B g.1.label g.2 := by
  induction L generalizing x with
  | nil => exact ⟨h,by simp⟩
  | cons t L ih =>
    rw [guardList] at h
    obtain ⟨w,y,⟨a,b⟩,g,rfl⟩ := Cut.join h
    simp only [zeros_iff,AffineTerm.value_add,coord_eval,AffineTerm.value_const,pack_r] at g
    have e : y = t.2 := funext fun i => by have := g i; omega
    subst y
    rw [show project (Fin.castAdd d) (pack w t.2) = w from funext fun i => pack_l ..]
    exact ⟨(ih a).1,List.forall_mem_cons.mpr ⟨b,(ih a).2⟩⟩

theorem Respects.sparse (h : Respects B P U) (W K : Nat) (le : d ≤ D) :
    Transfers B B P (sparsePaths U W K le) := by
  apply Transfers.unrolled
  · intro p r x y u m
    obtain ⟨L,l,g⟩ := Cut.union u
    obtain ⟨a,v⟩ := Cut.guards g
    have walk := CR.walk a
    clear u g a
    induction walk with
    | nil => exact m
    | @cons p u z q y x _ e t ih =>
      apply ih
      simp only [step,OrdinaryVASS.graph,guessed,List.mem_map,Prod.mk.injEq] at e
      obtain ⟨w,X,b,⟨_,⟨i,o,rfl⟩,eq,rfl⟩,rfl,f⟩ := e
      cases eq
      have mem := (subset_sub l).subset o
      obtain ⟨row,mr,rem⟩ := List.mem_flatMap.mp mem
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp rem
      apply h row mr _ _ _ m (v _ o) t.head
      intro j; have := f j; simp [addEffect,intVec,zero] at this ⊢; omega
  intro p r x y u m
  obtain ⟨t,l,g⟩ := Cut.union u
  obtain ⟨o,b⟩ := List.mem_filter.mp l
  obtain ⟨s,a⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨z,l,k⟩ := CR.act g
  rw [← beq_iff_eq.mp a]
  exact h _ o _ _ _ (by rw [beq_iff_eq.mp s]; exact m) l (CR.end_bound u) k

theorem ClosedAt.waves_safe (h : ClosedAt B T P) {A : Sets D d q} (g : Safe B P A)
    (W K : Nat) (le : d ≤ D) (n : Nat) : Safe B P (waves T A W K le n) := by
  induction n with
  | zero => exact h.seed g
  | succ n ih =>
    intro p x t
    exact ((h.extend (s := id) (H := waves T A W K le n) ih).sparse W K le).apply ih t

end AckermannBVASS.ClockTM
