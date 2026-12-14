import BoundedOne.Complexity.Stacks.StackControl

/-! A finite stack controller may use any selected registers of a larger
machine. The other registers retain their entire contents at every step. -/
namespace BoundedOne.StackPorts
open Turing TuringStacks StackControl

structure Ports (n m : Nat) where
  embed : Fin n → Fin m
  project : Fin m → Option (Fin n)
  leftInv : ∀ i, project (embed i) = some i

/-- The first n of m stacks, without shifting the public port numbers. -/
def prefixPorts (h : n ≤ m) : Ports n m where
  embed i := ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩
  project j := if h' : j.val < n then some ⟨j.val,h'⟩ else none
  leftInv i := by simp [i.isLt]

def shared (p : Ports n m) (outside : Fin m → List (Fin a))
    (inside : Memory n a) : Memory m a :=
  ⟨inside.inputHead,fun j => match p.project j with
    | some i => inside.stack i | none => outside j⟩

theorem shared_local (p : Ports n m) (outside : Fin m → List (Fin a))
    (inside : Memory n a) (i : Fin n) :
    (shared p outside inside).stack (p.embed i) = inside.stack i := by
  simp [shared,p.leftInv]

private def edits (p : Ports n m) (ed : Fin n → Edit a) (j : Fin m) : Edit a :=
  match p.project j with | some i => ed i | none => .keep

private def convert (p : Ports n m) : Op s n a → Op s m a
  | .halt b => .halt b
  | .step pc d ed => .step pc d (edits p ed)

abbrev routine (p : Ports n m) (r : Routine n a) : Routine m a :=
  ⟨r.states,r.start,fun pc x tops => convert p (r.op pc x (fun i => tops (p.embed i)))⟩

private theorem observe (p : Ports n m) (r : Routine n a) (v : Memory n a)
    (out : Fin m → List (Fin a)) (w) (pc : Fin r.states) :
    obs (routine p r) w pc (shared p out v) = convert p (obs r w pc v) := by
  simp only [obs,routine,shared,p.leftInv]

private theorem next (p : Ports n m) (v : Memory n a) (out : Fin m → List (Fin a))
    (w d ed) : update w (shared p out v) d (edits p ed) = shared p out (update w v d ed) := by
  simp only [shared,update,Memory.mk.injEq,true_and]
  funext j
  cases e : p.project j <;> simp [e,edits,edited]

theorem runs (p : Ports n m) (out : Fin m → List (Fin a)) (fit : ∀ i, (out i).length ≤ b)
    {r : Routine n a} {pc : Fin r.states} {v z : Memory n a} (h : Exec r w b pc v z answer) :
    Exec (routine p r) w b pc (shared p out v) (shared p out z) answer := by
  have safe (v : Memory n a) (ok : v.fits w b) : (shared p out v).fits w b := by
    refine ⟨ok.1,?_⟩
    intro j; cases e : p.project j with
    | none => simpa [shared,e] using fit j
    | some i => simpa [shared,e] using ok.2 i
  induction h with
  | halt ok obsEq => exact .halt (safe _ ok) (by rw [observe p r _ out w _,obsEq]; rfl)
  | @step pc v st d ed _ _ ok obsEq tail ih =>
    apply Exec.step (R:=routine p r) (st:=st) (d:=d) (ed:=edits p ed) (safe _ ok)
    · rw [observe p r _ out w _,obsEq]; rfl
    · rwa [next]

theorem shared_empty (p : Ports n m) : shared p (fun _ => []) (empty : Memory n a) = empty := by
  simp only [shared,empty,Memory.mk.injEq,true_and]
  funext j; cases p.project j <;> rfl

end BoundedOne.StackPorts
