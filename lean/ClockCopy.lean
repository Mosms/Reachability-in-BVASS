import Planar.Complexity.WordTime
import TargetFormulaSize
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks
variable {m : Nat} {a b c : Fin m}


def unary (n : Nat) : Word := List.replicate n 0

def set (s : Bank m) (r : Fin m) (n : Nat) := put s r (unary n)

def busy (a : Fin m) : Test m := fun ts => (ts a).isSome

def inc (a : Fin m) : Edits m := fun _ i => if i = a then .push 0 else .keep

def shift (a b c : Fin m) : Edits m :=
  fun _ i => if i = a then .pop else if i = b ∨ i = c then .push 0 else .keep

def copy (a b c : Fin m) : Cmd m :=
  .seq (.loop (busy a) (.act (shift a b c)))
    (.seq (.loop (busy b) (.act (shift b a a))) (.act (inc c)))

theorem change_inc (s : Bank m) (a : Fin m) (n : Nat) :
    change (inc a) (set s a n) = set s a (n+1) := by
  funext i
  by_cases h : i = a <;> simp [change,inc,set,put,h,edited,unary,List.replicate_succ]

def triple (s : Bank m) (a b c : Fin m) (x y z : Nat) :=
  set (set (set s a x) b y) c z

theorem copy_out (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : Bank m) (x y z : Nat) :
    Run (.loop (busy a) (.act (shift a b c))) (triple s a b c x y z) x
      (triple s a b c 0 (y+x) (z+x)) := by
  induction x generalizing y z with
  | zero =>
    exact .done (by simp [busy,tops,triple,set,put,ac,ab,unary])
  | succ x ih =>
    have e : change (shift a b c) (triple s a b c (x+1) y z) =
        triple s a b c x (y+1) (z+1) := by
      funext i
      by_cases ia : i = a
      · subst i; simp [change,shift,triple,set,put,ac,ab,unary,edited,List.replicate_succ]
      by_cases ib : i = b
      · subst i; simp [change,shift,triple,set,put,bc,ia,unary,edited,List.replicate_succ]
      by_cases ic : i = c <;> simp [change,shift,triple,set,put,ia,ib,ic,Ne.symm ac,unary,edited,List.replicate_succ]
    rw [Nat.add_comm x 1]
    refine .more (by simp [busy,tops,triple,set,put,ac,ab,unary,Nat.add_comm 1,List.replicate_succ])
      .act ?_
    rw [Nat.add_comm 1 x,e,show y+(x+1) = y+1+x by omega,show z+(x+1) = z+1+x by omega]
    exact ih .. 

theorem copy_back (_ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : Bank m) (x y z : Nat) :
    Run (.loop (busy b) (.act (shift b a a))) (triple s a b c x y z) y
      (triple s a b c (x+y) 0 z) := by
  induction y generalizing x with
  | zero => exact .done (by simp [busy,tops,triple,set,put,bc,unary])
  | succ y ih =>
    have e : change (shift b a a) (triple s a b c x (y+1) z) =
        triple s a b c (x+1) y z := by
      funext i
      by_cases ib : i = b
      · subst i; simp [change,shift,triple,set,put,bc,unary,edited,List.replicate_succ]
      by_cases ia : i = a
      · subst i; simp [change,shift,triple,set,put,ac,ib,unary,edited,List.replicate_succ]
      simp [change,shift,triple,set,put,ib,ia,unary,edited]
    rw [Nat.add_comm y 1]
    refine .more (by simp [busy,tops,triple,set,put,bc,unary,Nat.add_comm 1,List.replicate_succ])
      .act ?_
    rw [Nat.add_comm 1 y,e,show x+(y+1) = x+1+y by omega]
    exact ih ..


theorem copy_time (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (s : Bank m)
    (sb : s b = []) (sc : s c = []) (x : Nat) :
    Run (copy a b c) (set s a x) (x+(x+1)) (set (set s c (x+1)) a x) := by
  have l := copy_out ab ac bc s x 0 0
  simp only [Nat.zero_add] at l
  have r := copy_back ab ac bc s 0 x x
  rw [Nat.zero_add] at r
  have t : Run (copy a b c) (triple s a b c x 0 0) (x+(x+1)) (triple s a b c x 0 (x+1)) :=
    .seq l (.seq r (by unfold triple; rw [← change_inc]; exact .act))
  have e (z) : triple s a b c x 0 z = set (set s c z) a x := by
    funext i
    by_cases ia : i = a
    · subst i; simp [triple,set,put,ac,ab]
    by_cases ib : i = b
    · subst i; simp [triple,set,put,bc,ia,sb,unary]
    simp [triple,set,put,ia,ib]
  have clear : set s c 0 = s := by
    change put s c [] = s
    rw [← sc,put_same]
  rw [e,e,clear] at t
  exact t

end AckermannBVASS.ClockTM
