import Planar.Complexity.RoutineNetwork
import Planar.Complexity.Time
import BoundedOne.Complexity.Stacks.StackControl

namespace Planar.Time.NetworkMachine
open RoutineNetwork BoundedOne.Turing BoundedOne.TuringStacks BoundedOne.StackControl

abbrev Readout (m a : Nat) := InputSymbol × (Fin m → Option (Fin a))
abbrev Update (m a : Nat) := Move × (Fin m → Edit a)
abbrev Net (m a k : Nat) := RoutineNetwork.Network (Readout m a) (Update m a) k

def observe (w : List Bool) (s : Memory m a) : Readout m a :=
  (readInput w s.inputHead,fun j=>(s.stack j).head?)
def act (w : List Bool) (u : Update m a) (s : Memory m a) := update w s u.1 u.2
def empty (m a : Nat) : Memory m a := ⟨0,fun _=>[]⟩

private def labels (N : Net m a k) : List (LinkedPC N) :=
  (List.finRange k).flatMap fun j=>(List.finRange (N.size j)).map fun p=>⟨j,p⟩

private theorem listed (N : Net m a k) (q : LinkedPC N) : q∈labels N := by
  obtain ⟨j,p⟩:=q;exact List.mem_flatMap.mpr ⟨j,by simp,List.mem_map.mpr ⟨p,by simp,rfl⟩⟩

private def number (N : Net m a k) (q : LinkedPC N) : Fin ((labels N).length+1) :=
  ⟨(labels N).idxOf q,Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩

private def lookup (N : Net m a k) (s : Fin k) (i : Fin ((labels N).length+1)) : LinkedPC N :=
  ((labels N)[i.val]?).getD ⟨s,(N.block s).entry⟩

private theorem inverse (N : Net m a k) (s : Fin k) (q : LinkedPC N) : lookup N s (number N q)=q := by
  have h:=List.idxOf_lt_length_iff.mpr (listed N q)
  simp [lookup,number,List.getElem?_eq_getElem h,List.getElem_idxOf h]

def program (N : Net m a k) (s : Fin k) : Program where
  states:=(labels N).length+1
  stacks:=m
  alphabet:=a
  start:=number N (linked N s).entry
  op i sym top:=match (linked N s).step (lookup N s i) (sym,top) with
    | .halt b => .halt b
    | .move none q => .step (number N q) .stay (fun _=>.keep)
    | .move (some (d,es)) q => .step (number N q) d es

private def storeAt (N : Net m a k) (s : Fin k) (q : LinkedPC N) (x : Memory m a) :
    Store (program N s) := ⟨number N q,x.inputHead,x.stack⟩

theorem from_step (P : Program) (w : List Bool) (x : Store P) (t : Nat) :
    executeFrom P w x (t+1)=executeFrom P w (step P w x) t := by
  induction t with | zero => rfl | succ t ih => exact congrArg (step P w) ih

private theorem simulate (N : Net m a k) (s : Fin k) (w : List Bool) {q : LinkedPC N} {x y : Memory m a}
    (h : Runs (linked N s) (observe w) (silentExec (act w)) q x n b y) (hd : x.inputHead≤w.length+1) :
    instruction (program N s) w (executeFrom (program N s) w (storeAt N s q x) n)=.halt b ∧
    (executeFrom (program N s) w (storeAt N s q x) n).stack=y.stack := by
  induction h with
  | @ret q x b stop =>
    unfold observe at stop
    simp [executeFrom,BoundedOne.TuringStacks.instruction,storeAt,program,inverse,stop]
  | @tick q x u r n b y go _ ih =>
    rw [from_step]
    have jump : step (program N s) w (storeAt N s q x)=storeAt N s r (silentExec (act w) u x) := by
      cases u with
      | none => simp [step,BoundedOne.TuringStacks.instruction,storeAt,program,inverse,←show observe w x=(readInput w x.inputHead,fun j=>(x.stack j).head?) from rfl,go,silentExec,move,Nat.min_eq_left hd,edited]
      | some z => obtain ⟨d,e⟩:=z;simp [step,BoundedOne.TuringStacks.instruction,storeAt,program,inverse,←show observe w x=(readInput w x.inputHead,fun j=>(x.stack j).head?) from rfl,go,silentExec,act,update]
    rw [jump]
    exact ih (by cases u with | none=>exact hd | some u=>exact Nat.min_le_right ..)

theorem initialStore (P : Program) (w : List Bool) (n : Nat) :
    execute P w n=executeFrom P w ⟨P.start,0,fun _=>[]⟩ n := by
  induction n with | zero => rfl | succ n ih => exact congrArg (step P w) ih

/-- Every local update and each intervening return take two physical steps.
The result is observed immediately upon entering the final halting state. -/
theorem time (N : Net m a k) (s : Fin k) (w : List Bool) (out : Memory m a)
    (h : Complete N (observe w) (act w) s (empty m a) times hops b out) :
    result (compile (program N s)) w (2*(times.sum+hops))=some b := by
  apply result_compiled
  rw [initialStore]
  exact (simulate N s w (linked_complete N _ _ h) (Nat.zero_le _)).1

/-- The network returns its complete register bank at the same time as its Boolean answer. -/
theorem stack_eq_of_complete (N : Net m a k) (s : Fin k) (w : List Bool) (out : Memory m a)
    (h : Complete N (observe w) (act w) s (empty m a) times hops b out) :
    (execute (program N s) w (times.sum+hops)).stack = out.stack := by
  rw [initialStore]
  exact (simulate N s w (linked_complete N _ _ h) (Nat.zero_le _)).2

theorem upper (N : Net m a k) (s : Fin k) (L : Language) (c d : Nat)
    (h : ∀ w,∃times hops b out,Complete N (observe w) (act w) s (empty m a) times hops b out ∧
      times.sum+hops≤2^(c*(w.length+1)^d) ∧ (b=true ↔ L w)) : EXPTIME L := by
  refine ⟨compile (program N s),c+1,d,?_⟩;intro w
  obtain ⟨times,hops,b,out,run,le,yes⟩:=h w
  refine ⟨_,b,?_,time N s w out run,yes⟩
  have one:=Nat.one_le_pow d (w.length+1) (by omega)
  have eq:2*2^(c*(w.length+1)^d)=2^(c*(w.length+1)^d+1) := by rw [Nat.pow_succ,Nat.mul_comm]
  have mul:=Nat.mul_le_mul_left 2 le;rw [eq] at mul
  exact Nat.le_trans mul (Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul];omega))

end Planar.Time.NetworkMachine
