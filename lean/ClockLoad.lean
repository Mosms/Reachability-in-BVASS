import ClockBudget
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram TuringStacks
variable {m : Nat} {a b c : Fin m}
open Joint.Effective.Geometric LinearBVASS
open Planar.Time Planar.Time.RoutineNetwork Planar.Time.NetworkMachine Planar.Time.WordTime
open BoundedOne.Turing


def symbol (z : Bool) : Sym := if z then 2 else 1

def preload (b : Fin m) (w : List Bool) : Bank m :=
  put (fun _ => []) b (w.reverse.map symbol)

def loadBit (a b : Fin m) (z : Bool) (i : Fin m) : Edit 3 :=
  if i = a then .push 0 else if i = b then .push (symbol z) else .keep

def reader (a b : Fin m) : Block m :=
  ⟨1,0,fun _ o => match o.1 with
    | .leftEnd => .move (.right, fun _ => .keep) 0
    | .bit z => .move (.right, loadBit a b z) 0
    | .rightEnd => .halt true⟩

def afterRead (a b : Fin m) (w : List Bool) : StackControl.Memory m 3 :=
  ⟨w.length+1,set (preload b w) a w.length⟩

theorem move_read (ab : a ≠ b) (u : List Bool) (z : Bool) (tail : List Bool) :
    act (u ++ z::tail) (.right, loadBit a b z) (afterRead a b u) =
      afterRead a b (u++[z]) := by
  unfold act StackControl.update afterRead
  congr 1
  · simp [move]
  funext i
  by_cases ia : i = a
  · subst i; simp [loadBit,set,put,edited,unary,List.replicate_succ]
  by_cases ib : i = b
  · subst i; simp [loadBit,set,put,Ne.symm ab,edited,preload]
  simp [loadBit,set,put,ia,ib,edited,preload]

theorem read_tail (ab : a ≠ b) (u t : List Bool) :
    Runs (reader a b).code (observe (u++t)) (act (u++t)) (reader a b).code.entry (afterRead a b u)
      t.length true (afterRead a b (u++t)) := by
  induction t generalizing u with
  | nil =>
    simp only [List.append_nil]
    exact .ret (by simp [reader,observe,afterRead,readInput])
  | cons z t ih =>
    refine .tick (u := (.right,loadBit a b z)) (q' := (reader a b).code.entry) ?_ ?_
    · simp [reader,observe,afterRead,readInput]
    rw [move_read ab]
    simpa using ih (u++[z])

theorem load_time (ab : a ≠ b) (w : List Bool) :
    Runs (reader a b).code (observe w) (act w) (reader a b).code.entry
      (NetworkMachine.empty m 3) (w.length+1) true (afterRead a b w) := by
  refine .tick (u := (.right,fun _ => .keep)) (q' := (reader a b).code.entry) rfl ?_
  have e : act w (.right,fun _ => .keep) (NetworkMachine.empty m 3) = afterRead a b [] := by
    unfold act StackControl.update NetworkMachine.empty afterRead
    congr 1
    funext i; simp [edited,set,preload,unary,put]
  rw [e]
  simpa using read_tail ab [] w

end AckermannBVASS.ClockTM
