import ClockCopy
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks
variable {m : Nat} {a b c : Fin m}


def pop (c : Fin m) : Edits m := fun _ i => if i = c then .pop else .keep

def repeatCall (c : Fin m) (body : Cmd m) := Cmd.loop (busy c) (.seq (.act (pop c)) body)

def Ready (s : Bank m) (b : Fin m) (L : List (Fin m)) := s b = [] ∧ ∀ i ∈ L, s i = []

def Computes (body : Cmd m) (a b : Fin m) (L : List (Fin m)) (f : Nat → Nat) (C : Nat) :=
  ∀ s, Ready s b L → ∀ x, ∃ n, Run body (set s a x) n (set s a (f x)) ∧
    n+C*x ≤ C*f x

theorem pop_value (ac : a ≠ c) (s : Bank m) (x n : Nat) :
    change (pop c) (set (set s c (n+1)) a x) = set (set s c n) a x := by
  funext i
  by_cases h : i = c
  · subst i; simp [change,pop,set,put,Ne.symm ac,edited,unary,List.replicate_succ]
  simp [change,pop,set,put,h,edited]

theorem repeat_time {L : List (Fin m)} {body : Cmd m} (ac : a ≠ c) (bc : b ≠ c)
    (nc : c ∉ L) (code : Computes body a b L f C)
    (s : Bank m) (clean : Ready s b (c::L)) (n x : Nat) :
    ∃ u, Run (repeatCall c body) (set (set s c n) a x) u (set s a (iterate f n x)) ∧
      u+C*x ≤ n+C*iterate f n x := by
  induction n generalizing x with
  | zero =>
    have e : set s c 0 = s := by
      change put s c [] = s
      rw [← clean.2 c List.mem_cons_self,put_same]
    rw [e,iterate_zero]
    exact ⟨0,.done (by simp [busy,tops,set,put,Ne.symm ac,clean.2 c List.mem_cons_self]),by omega⟩
  | succ n ih =>
    have t : Ready (set s c n) b L := by
      constructor
      · simp [set,put,bc,clean.1]
      intro i g
      have ic : i ≠ c := by rintro rfl; contradiction
      simp [set,put,ic,clean.2 i (List.mem_cons_of_mem _ g)]
    obtain ⟨v,run,bound⟩ := code _ t x
    obtain ⟨u,tail,h⟩ := ih (f x)
    rw [iterate]
    refine ⟨1+v+u,.more ?_ (.seq .act ?_) tail,by omega⟩
    · simp [busy,tops,set,put,Ne.symm ac,unary,List.replicate_succ]
    rw [pop_value ac]; exact run

def clock (a b : Fin m) : List (Fin m) → Cmd m
  | [] => .act (inc a)
  | c::L => .seq (copy a b c) (repeatCall c (clock a b L))

theorem clock_time (h : (a::b::L).Nodup) :
    Computes (clock a b L) a b L (F L.length) (1+3*L.length) := by
  induction L with
  | nil =>
    intro s _ x
    refine ⟨1,?_,?_⟩
    · rw [List.length_nil,F,← change_inc]; exact .act
    simp [F,Nat.add_comm]
  | cons c L ih =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at h
    obtain ⟨⟨ab,ac,al⟩,⟨bc,bl⟩,nc,nd⟩ := h
    have run := ih (by simp [ab,al,bl,nd])
    intro s hs x
    obtain ⟨u,g,lim⟩ := repeat_time ac bc nc run s hs (x+1) x
    rw [clock,List.length_cons,F]
    refine ⟨_,.seq (copy_time ab ac bc s hs.1 (hs.2 _ List.mem_cons_self) x) g,?_⟩
    have big := iterate_ge_add _ (F_ge_succ L.length) (x+1) x
    rw [Nat.mul_succ,← Nat.add_assoc 1 (3*L.length) 3,Nat.add_mul (1+3*L.length) 3,Nat.add_mul (1+3*L.length) 3]
    omega

end AckermannBVASS.ClockTM
