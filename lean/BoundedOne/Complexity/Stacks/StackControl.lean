import BoundedOne.Complexity.TuringStacks

/-! Linking finite-control stack subroutines. Each block sees only the
input symbol and stack tops. A Boolean return either halts or transfers
control to another block, preserving every stack. The bound applies to
all intermediate states of all invocations, including loop iterations. -/
namespace BoundedOne.StackControl
open Turing TuringStacks

structure Routine (m a : Nat) where
  states : Nat
  start : Fin states
  op : Fin states → InputSymbol → (Fin m → Option (Fin a)) → Op states m a

abbrev Routine.program (R : Routine m a) : Program := ⟨R.states,m,a,R.start,R.op⟩

structure Memory (m a : Nat) where
  inputHead : Nat
  stack : Fin m → List (Fin a)

def Memory.fits (mem : Memory m a) (w : List Bool) (bound : Nat) : Prop :=
  mem.inputHead ≤ w.length+1 ∧ ∀ j, (mem.stack j).length ≤ bound

def update (w : List Bool) (mem : Memory m a) (d : Move) (ed : Fin m → Edit a) : Memory m a :=
  ⟨min (move d mem.inputHead) (w.length+1),fun j => edited (ed j) (mem.stack j)⟩

def obs (R : Routine m a) (w : List Bool) (pc : Fin R.states) (mem : Memory m a) :=
  R.op pc (readInput w mem.inputHead) (fun j => (mem.stack j).head?)

inductive Exec (R : Routine m a) (w : List Bool) (bound : Nat) :
    Fin R.states → Memory m a → Memory m a → Bool → Prop
  | halt : mem.fits w bound → obs R w pc mem = .halt answer → Exec R w bound pc mem mem answer
  | step : mem.fits w bound → obs R w pc mem = .step st d ed →
      Exec R w bound st (update w mem d ed) dst answer → Exec R w bound pc mem dst answer

theorem Exec.endFits (h : Exec R w b pc mem dst answer) : dst.fits w b := by
  induction h with | halt fit _ => exact fit | step _ _ _ ih => exact ih

theorem Exec.weaken (h : Exec R w b pc mem dst answer) (hb : b ≤ c) :
    Exec R w c pc mem dst answer := by
  induction h with
  | halt fit e => exact .halt ⟨fit.1,fun j => Nat.le_trans (fit.2 j) hb⟩ e
  | step fit e _ ih => exact .step ⟨fit.1,fun j => Nat.le_trans (fit.2 j) hb⟩ e ih

inductive Route (blocks : Nat) | halt (b : Bool) | go (label : Fin blocks)

structure Network (m a : Nat) where
  count : Nat
  entry : Fin count
  block : Fin count → Routine m a
  route : Fin count → Bool → Route count

abbrev Address (N : Network m a) := (label : Fin N.count) × Fin (N.block label).states

private def addresses (N : Network m a) : List (Address N) :=
  (List.finRange N.count).flatMap (fun label =>
    (List.finRange (N.block label).states).map (fun pc => ⟨label,pc⟩))

private theorem address_mem (N : Network m a) (i : Address N) : i ∈ addresses N := by
  rcases i with ⟨label,pc⟩
  exact List.mem_flatMap.mpr ⟨label,by simp,List.mem_map.mpr ⟨pc,by simp,rfl⟩⟩

def address (N : Network m a) (i : Address N) : Fin ((addresses N).length+1) :=
  ⟨(addresses N).idxOf i, Nat.lt_succ_of_le (List.idxOf_le_length ..)⟩

def lookup (N : Network m a) (i : Fin ((addresses N).length+1)) : Address N :=
  ((addresses N)[i.val]?).getD ⟨N.entry,(N.block N.entry).start⟩

@[simp] theorem lookup_address (N : Network m a) (i : Address N) :
    lookup N (address N i) = i := by
  have ix := List.idxOf_lt_length_iff.mpr (address_mem N i)
  simp [lookup,address,List.getElem?_eq_getElem ix,List.getElem_idxOf ix]

def linkedAction (N : Network m a) (label : Fin N.count)
    (localOp : Op (N.block label).states m a) : Op ((addresses N).length+1) m a :=
  match localOp with
  | .step pc d ed => .step (address N ⟨label,pc⟩) d ed
  | .halt answer => match N.route label answer with
    | .halt result => .halt result
    | .go next => .step (address N ⟨next,(N.block next).start⟩) .stay (fun _ => .keep)

def link (N : Network m a) : Routine m a where
  states := (addresses N).length+1
  start := address N ⟨N.entry,(N.block N.entry).start⟩
  op i input tops :=
    let loc := lookup N i
    linkedAction N loc.1 ((N.block loc.1).op loc.2 input tops)

theorem linked_obs (N : Network m a) (label : Fin N.count) (pc : Fin (N.block label).states)
    (mem : Memory m a) (w : List Bool) :
    obs (link N) w (address N ⟨label,pc⟩) mem = linkedAction N label (obs (N.block label) w pc mem) := by
  unfold obs link
  dsimp only
  rw [lookup_address]

/-- A finite route through the block graph. Back-edges implement loops. -/
inductive Flow (N : Network m a) (w : List Bool) (bound : Nat) :
    Fin N.count → Memory m a → Memory m a → Bool → Prop
  | halt : Exec (N.block label) w bound (N.block label).start mem dst ret →
      N.route label ret = .halt answer → Flow N w bound label mem dst answer
  | go : Exec (N.block label) w bound (N.block label).start mem mid ret →
      N.route label ret = .go nxt → Flow N w bound nxt mid dst answer →
      Flow N w bound label mem dst answer

private theorem after_block (N : Network m a) (label : Fin N.count)
    {pc : Fin (N.block label).states}
    (localRun : Exec (N.block label) w b pc mem mid ret)
    (rest : ∀ q, obs (N.block label) w q mid = .halt ret →
      Exec (link N) w b (address N ⟨label,q⟩) mid dst answer) :
    Exec (link N) w b (address N ⟨label,pc⟩) mem dst answer := by
  induction localRun with
  | halt _ stop => exact rest _ stop
  | step fit hop _ ih =>
    apply Exec.step fit _ (ih rest)
    rw [linked_obs,hop,linkedAction]
    rfl

theorem Flow.run (h : Flow N w b label mem dst answer) :
    Exec (link N) w b (address N ⟨label,(N.block label).start⟩) mem dst answer := by
  induction h with
  | halt inside ret =>
    apply after_block _ _ inside
    intro q stop
    apply Exec.halt inside.endFits
    rw [linked_obs,stop,linkedAction,ret]
    rfl
  | @go label _ mid _ nxt _ _ inside jump _ tail =>
    apply after_block _ _ inside
    intro q stop
    have fit := inside.endFits
    apply Exec.step (st := address N ⟨nxt,(N.block nxt).start⟩) (d := .stay) (ed := fun _ => .keep) fit
    · rw [linked_obs,stop,linkedAction,jump]; rfl
    · have same : update w mid .stay (fun _ => .keep) = mid := by
        cases mid; simp_all [update,move,edited,Memory.fits]
      rwa [same]

def store (R : Routine m a) (pc : Fin R.states) (mem : Memory m a) : Store R.program :=
  ⟨pc,mem.inputHead,mem.stack⟩

private theorem advance (P : Program) (w : List Bool) (s : Store P) (n : Nat) :
    executeFrom P w s (n+1) = executeFrom P w (TuringStacks.step P w s) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (TuringStacks.step P w) ih

theorem Exec.logical (h : Exec R w b pc mem dst answer) :
    ∃ n, TuringStacks.instruction R.program w (executeFrom R.program w (store R pc mem) n) =
      .halt answer := by
  induction h with
  | halt _ stop => exact ⟨0,stop⟩
  | @step pc mem st d ed _ _ _ hop _ ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    rw [advance]
    have e : TuringStacks.instruction R.program w (store R pc mem) = .step st d ed := hop
    simp only [TuringStacks.step,e]
    exact hn

theorem Exec.physical (h : Exec R w b pc mem dst answer) :
    ∃ n, Turing.instruction (compile R.program) w
      (machineFrom R.program w (store R pc mem) (2*n)) = .halt answer := by
  obtain ⟨n,hn⟩ := h.logical
  exact ⟨n,halt_compiled_from _ _ _ _ _ hn⟩

theorem Exec.stack_bound (h : Exec R w b pc mem dst answer) :
    ∀ n j, ((executeFrom R.program w (store R pc mem) n).stack j).length ≤ b := by
  induction h with
  | @halt pc mem answer fit stop =>
    have stay (n) : executeFrom R.program w (store R pc mem) n = store R pc mem := by
      induction n with
      | zero => rfl
      | succ n ih =>
        have e : TuringStacks.instruction R.program w (store R pc mem) = .halt answer := stop
        simp only [executeFrom,ih,TuringStacks.step,e]
    intro n j
    rw [stay n]
    exact fit.2 j
  | @step pc mem st d ed _ _ fit hop _ ih =>
    intro n j
    cases n with
    | zero => exact fit.2 _
    | succ n =>
      have e : TuringStacks.instruction R.program w (store R pc mem) = .step st d ed := hop
      rw [advance]
      simp only [TuringStacks.step,e]
      exact ih n j

def empty : Memory m a := ⟨0,fun _ => []⟩

theorem closed_exec {R : Routine m a} (w : List Bool) (n : Nat) :
    executeFrom R.program w (store R R.start empty) n = execute R.program w n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (TuringStacks.step R.program w) ih

theorem Flow.closed (h : Flow N w b N.entry empty dst answer) :
    (∃ n, TuringStacks.instruction (link N).program w
      (execute (link N).program w n) = .halt answer) ∧
    ∀ n j, ((execute (link N).program w n).stack j).length ≤ b := by
  have run : Exec (link N) w b (link N).start empty dst answer := h.run
  obtain ⟨n,hn⟩ := run.logical
  exact ⟨⟨n,closed_exec .. ▸ hn⟩,fun t j => closed_exec .. ▸ run.stack_bound t j⟩

end BoundedOne.StackControl
