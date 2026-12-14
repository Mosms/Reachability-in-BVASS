import BoundedOne.Complexity.BinarySyntax
import BoundedOne.Complexity.Stacks.StackInit
import BoundedOne.Complexity.Stacks.StackPorts

/-! Input validation followed by physical padded-board initialization. -/
namespace BoundedOne.StackFront
open StackControl StackLoops Turing TuringStacks TuringInput

def rewind (m a : Nat) : Routine m a := ⟨1,0,fun _ char _ => match char with
  | .leftEnd => .halt true
  | _ => .step 0 .left (fun _ => .keep)⟩

theorem rewind_run (w : List Bool) (s : Fin m → List (Fin a)) (i : Nat)
    (room : ∀ j, (s j).length≤B) (pos : i≤w.length+1) :
    Exec (rewind m a) w B (rewind m a).start ⟨i,s⟩ ⟨0,s⟩ true := by
  induction i with
  | zero => exact .halt ⟨pos,room⟩ rfl
  | succ i ih =>
    apply Exec.step (st := (0 : Fin 1)) (d:=.left) (ed:=fun _ => .keep) ⟨pos,room⟩
    · simp [obs,rewind,readInput]; cases w[i]? <;> rfl
    · simpa [rewind,update,move,edited,Nat.min_eq_left (by omega : i≤w.length+1)] using ih (by omega)

def init := StackPorts.routine (StackPorts.prefixPorts (by decide : 8≤64)) StackInit.routine
def prepared (w : Bits) : Memory 64 3 :=
  StackPorts.shared (StackPorts.prefixPorts (by decide : 8≤64)) (fun _ => [])
    (StackInit.bank (StackInit.wd w) (StackInit.count w) (StackInit.length w) 0 0)

theorem init_runs (w : Bits) :
    Exec init w (StackInit.budget w) init.start empty (prepared w) true := by
  unfold init prepared
  simpa only [StackPorts.shared_empty,StackPorts.routine] using StackPorts.runs
    (StackPorts.prefixPorts (by decide : 8≤64)) (fun _ => []) (by simp) (StackInit.runs w)

/-- False returns immediately; true transfers to the second block. -/
def guardNet (test body : Routine m a) : Network m a :=
  ⟨2,0,fun j => if j=0 then test else body,
    fun j b => if j=0 ∧ b then .go 1 else .halt b⟩

def guard (test body : Routine m a) := link (guardNet test body)

theorem reject (R S : Routine m a) (h : Exec R w B R.start source final false) :
    Exec (guard R S) w B (guard R S).start source final false := by
  have flow : Flow (guardNet R S) w B (0 : Fin 2) source final false :=
    .halt (ret:=false) (by simpa [guardNet] using h) (by simp [guardNet])
  exact flow.run

theorem accept (R S : Routine m a) (h : Exec R w B R.start source mid true)
    (tail : Exec S w B S.start mid final answer) :
    Exec (guard R S) w B (guard R S).start source final answer := by
  have last : Flow (guardNet R S) w B (1 : Fin 2) mid final answer :=
    .halt (ret:=answer) (by simpa [guardNet] using tail) (by simp [guardNet])
  have full : Flow (guardNet R S) w B (0 : Fin 2) source final answer :=
    .go (ret:=true) (by simpa [guardNet] using h) (by simp [guardNet]) last
  exact full.run

def routine := guard (BinarySyntax.physical BinarySyntax.instanceReader 64 3) (seq (rewind 64 3) init)

theorem runs (w : Bits) :
    ∃ final answer, Exec routine w (StackInit.budget w) routine.start empty final answer ∧
      (answer=true ↔ ∃ g t, w=encode g t) ∧ (answer=true → final=prepared w) := by
  obtain ⟨pos,b,h,ok⟩ := BinarySyntax.valid_input_keeps (m:=64) (a:=3) (k:=StackInit.budget w)
    w (fun _ => []) (by simp)
  cases b with
  | false => exact ⟨_,false,reject _ _ h,ok,by simp⟩
  | true =>
    have back := rewind_run w (fun _ : Fin 64 => ([] : List (Fin 3))) pos (B:=StackInit.budget w)
      (by simp) h.endFits.1
    exact ⟨prepared w,true,accept _ _ h (seq_runs back (init_runs w)),ok,by simp⟩

end BoundedOne.StackFront
