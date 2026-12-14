import ClockLoad
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks
variable {m : Nat} {a b c : Fin m}
open Joint.Effective.Geometric LinearBVASS
open Planar.Time Planar.Time.RoutineNetwork Planar.Time.NetworkMachine Planar.Time.WordTime
open BoundedOne.Turing


structure Allocation (m D : Nat) where
  input : Fin m
  out : Fin m
  tmp : Fin m
  count : Fin m
  more : List (Fin m)
  len : more.length = 2*D-2
  distinct : (input::out::tmp::count::more).Nodup

theorem allocate (l : 2*D-2+4 ≤ m) : Nonempty (Allocation m D) := by
  let L := (List.finRange m).take (2*D-2+4)
  have len : L.length = 2*D-2+4 := by simp [L,Nat.min_eq_left l]
  have nd : L.Nodup := (List.nodup_finRange m).take
  match L with
  | i::a::b::c::t =>
    simp only [List.length_cons] at len
    exact ⟨⟨i,a,b,c,t,by omega,nd⟩⟩
  | [] | [_] | [_,_] | [_,_,_] => simp at len

def loaded (A : Allocation m D) (k : Nat) (w : List Bool) :=
  set (preload A.input w) A.out (bvassTime D k w.length)

def prefixCode (A : Allocation m D) (k : Nat) :=
  timedClock A.out A.tmp A.count A.more k

theorem prefix_time (hd : 2 ≤ D) (A : Allocation m D) (k : Nat) (w : List Bool) :
    ∃ n, Run (prefixCode A k) (afterRead A.out A.input w).stack n (loaded A k w) ∧
      n ≤ (1+3*(A.more.length+1))*bvassTime D k w.length := by
  have h := List.nodup_cons.mp A.distinct
  have fresh (j) (u : j ∈ A.tmp::A.count::A.more) : preload A.input w j = [] := by
    have ne : j ≠ A.input := by rintro rfl; exact h.1 (List.mem_cons_of_mem _ u)
    simp [preload,put,ne]
  exact timed_cost h.2 A.len hd ⟨fresh _ List.mem_cons_self,
    fun j g => fresh j (List.mem_cons_of_mem _ g)⟩ _ _

def Padded (D k : Nat) (L : Language) :=
  ∃ m, ∃ A : Allocation m D, ∃ cmd : Cmd m, ∃ accept : Test m,
    ∃ f, Elementary id f ∧ ∀ w, ∃ n t,
      Run cmd (loaded A k w) n t ∧ n ≤ f (bvassTime D k w.length) ∧
      (accept (tops t) = true ↔ L w)

theorem time_bound_of_padded_program (hd : 2 ≤ D) (h : Padded D k L) : InFWithIteratedPadding (2*D-1) L := by
  obtain ⟨m,A,cmd,accept,f,sf,body⟩ := h
  let c := Cmd.seq (prefixCode A k) cmd
  let a := 1+3*(A.more.length+1)
  have y : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have cost : Elementary id (fun s => 2*(s+factor c*(a*s+f s+1)+3)) := by elem_nat
  obtain ⟨b,g⟩ := cost
  refine ⟨k+b,machine (reader A.out A.input) c accept,?_⟩
  intro w
  have ne : A.out ≠ A.input := by
    intro e
    exact (List.nodup_cons.mp A.distinct).1 (by rw [← e]; exact List.mem_cons_self)
  obtain ⟨u,p,up⟩ := prefix_time hd A k w
  obtain ⟨n,t,r,v,ans⟩ := body w
  obtain ⟨T,lim,stop⟩ := WordTime.physical _ c accept w (load_time ne w)
    (Nat.le_refl _) (.seq p r)
  refine ⟨T,_,?_,stop,ans⟩
  rw [show 2*D-1-1 = 2*D-2 by omega]
  apply Nat.le_trans lim
  apply Nat.le_trans _ (Nat.le_trans (g (bvassTime D k w.length))
    (Nat.le_trans (mono hd (Nat.le_refl _) (Nat.le_refl _)) (budget_le_bvass_time_after_composition hd k b w.length)))
  have big : w.length+1 ≤ bvassTime D k w.length :=
    Nat.le_trans (Nat.succ_le_succ (LinearBVASS.grow ..)) (F_ge_succ ..)
  exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.add_le_add big
    (Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add up v)))) _)

end AckermannBVASS.ClockTM

