import ClockLoop
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks
variable {m : Nat} {a b c : Fin m}

open Joint.Effective.Geometric LinearBVASS

def fixedCalls (cmd : Cmd m) : Nat → Cmd m
  | 0 => .skip
  | k+1 => .seq cmd (fixedCalls cmd k)

theorem fixed_time {cmd : Cmd m} (h : Computes cmd a b L f C) (k : Nat) :
    Computes (fixedCalls cmd k) a b L (iterate f k) C := by
  intro s hs x
  induction k generalizing x with
  | zero => exact ⟨0,.skip,by simp⟩
  | succ k ih =>
    obtain ⟨v,r,hv⟩ := h s hs x
    obtain ⟨w,t,hw⟩ := ih (f x)
    exact ⟨_,.seq r t,by rw [iterate]; omega⟩

def timedClock (a b c : Fin m) (L : List (Fin m)) (k : Nat) :=
  Cmd.seq (fixedCalls (clock a b L) k) (clock a b (c::L))

theorem timed_cost (h : (a::b::c::L).Nodup) (le : L.length = 2*D-2) (hd : 2 ≤ D)
    (clean : Ready s b (c::L)) (x k : Nat) :
    ∃ n, Run (timedClock a b c L k) (set s a x) n (set s a (bvassTime D k x)) ∧
      n ≤ (1+3*(L.length+1))*bvassTime D k x := by
  have sub : (a::b::L).Nodup :=
    h.sublist (.cons_cons a (.cons_cons b (.cons c (.refl _))))
  obtain ⟨u,g,hu⟩ := fixed_time (clock_time sub) k s
    ⟨clean.1,fun j m => clean.2 j (List.mem_cons_of_mem _ m)⟩ x
  obtain ⟨v,t,hv⟩ := clock_time h s clean (iterate (F L.length) k x)
  have eq : bvassTime D k x = F (c::L).length (iterate (F L.length) k x) := by
    unfold bvassTime budget; rw [List.length_cons,le,show 2*D-2+1 = 2*D-1 by omega]
  rw [eq]
  refine ⟨_,.seq g t,?_⟩
  rw [List.length_cons] at hv ⊢
  have inc := Nat.mul_le_mul_right (iterate (F L.length) k x)
    (show 1+3*L.length ≤ 1+3*(L.length+1) by omega)
  omega

end AckermannBVASS.ClockTM

