import BoundedOne.Complexity.Turing

/-! A cell-level compiler for finite-control multistack programs. Each
logical step takes two physical TM steps. The auxiliary tape paired with
each stack keeps one pending symbol, always in its cell zero. -/
namespace BoundedOne.TuringStacks
open Turing

@[local simp] private theorem right_cases {α : Sort _} (l r : Fin n → α) (j : Fin n) :
    Fin.addCases (motive := fun _ => α) l r (j.addNat n) = r j := by
  rw [← Fin.natAdd_eq_addNat, Fin.addCases_right]

inductive Edit (a : Nat) | keep | pop | push (symbol : Fin a)
inductive Op (q m a : Nat)
  | halt (answer : Bool)
  | step (state : Fin q) (input : Move) (edits : Fin m → Edit a)

structure Program where
  states : Nat
  stacks : Nat
  alphabet : Nat
  start : Fin states
  op : Fin states → InputSymbol → (Fin stacks → Option (Fin alphabet)) → Op states stacks alphabet

structure Store (P : Program) where
  state : Fin P.states
  inputHead : Nat
  stack : Fin P.stacks → List (Fin P.alphabet)

def edited (e : Edit a) (s : List (Fin a)) : List (Fin a) :=
  match e with | .keep => s | .pop => s.tail | .push x => x::s

def instruction (P : Program) (w : List Bool) (s : Store P) :=
  P.op s.state (readInput w s.inputHead) (fun j => (s.stack j).head?)

def step (P : Program) (w : List Bool) (s : Store P) : Store P :=
  match instruction P w s with
  | .halt _ => s
  | .step st d ed => ⟨st,min (move d s.inputHead) (w.length+1),fun j => edited (ed j) (s.stack j)⟩

def execute (P : Program) (w : List Bool) : Nat → Store P
  | 0 => ⟨P.start,0,fun _ => []⟩
  | t+1 => step P w (execute P w t)

private def sym : Option (Fin a) → Fin (a+1)
  | none => 0
  | some x => x.succ

private def unsym (d : Fin (a+1)) : Option (Fin a) := Fin.cases none some d

private theorem read_sym (x : Option (Fin a)) : unsym (sym x) = x := by
  cases x <;> simp [sym,unsym]

private def cells : List (Fin a) → Nat → Fin (a+1)
  | [],_ => 0
  | x::xs,i => if i = xs.length+1 then x.succ else cells xs i

private theorem cells_above (s : List (Fin a)) (hi : s.length < i) : cells s i = 0 := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at hi
    simp [cells,show i ≠ xs.length+1 by omega,ih (by omega)]

private theorem cells_top (s : List (Fin a)) : cells s s.length = sym s.head? := by
  cases s <;> simp [cells,sym]

/-- Cell zero is the bottom marker. Positive cells up to the length store
    the word from bottom to top. All later cells are blank. -/
def contents (word : List (Fin a)) (cell : Nat) : Fin (a+1) := cells word cell

theorem contents_blank (word : List (Fin a)) (outside : word.length < cell) :
    contents word cell = 0 := cells_above word outside

theorem contents_index (word : List (Fin a)) (i : Nat) (inside : i < word.length) :
    contents word (i+1) = (word.reverse[i]'(by simpa using inside)).succ := by
  induction word with
  | nil => simp at inside
  | cons x xs ih =>
    by_cases h : i = xs.length
    · subst i
      simp [contents,cells,List.getElem_append_right]
    · have before : i < xs.length := by simp at inside; omega
      simp [contents,cells,h]
      rw [List.getElem_append_left (show i < xs.reverse.length by simpa using before)]
      exact ih before

private def erase (e : Edit a) (old : Fin (a+1)) := match e with | .pop => 0 | _ => old
private def pending : Edit a → Fin (a+1) | .push x => x.succ | _ => 0
private def motion : Edit a → Move | .push _ => .right | .pop => .left | .keep => .stay
private def commit (x old : Fin (a+1)) := if x = 0 then old else x

private def update (f : Nat → α) (atCell : Nat) (v : α) (i : Nat) :=
  if i = atCell then v else f i

private theorem edit_head (e : Edit a) (s : List (Fin a)) :
    move (motion e) s.length = (edited e s).length := by
  cases e <;> cases s <;> simp [motion,move,edited]

private theorem edit_cells (e : Edit a) (s : List (Fin a)) (i : Nat) :
    let h := s.length
    let old := cells s
    let mid := update old h (erase e (old h))
    let h' := move (motion e) h
    update mid h' (commit (pending e) (mid h')) i = cells (edited e s) i := by
  cases e with
  | keep =>
    by_cases h : i = s.length <;> simp [update,commit,pending,erase,move,motion,edited,h]
  | pop =>
    cases s with
    | nil => simp [update,commit,pending,erase,move,motion,edited,cells]
    | cons x xs =>
      by_cases h : i = xs.length+1 <;> by_cases hh : i = xs.length <;>
        simp_all [update,commit,pending,erase,move,motion,edited,cells,cells_above]
  | push x =>
    have nz : x.succ ≠ 0 := by exact Fin.ne_of_val_ne (by simp)
    by_cases h : i = s.length+1 <;> by_cases hh : i = s.length <;>
      simp_all [update,commit,pending,erase,move,motion,edited,cells]

private abbrev splitIx {m n} {α : Sort _} (l : Fin m → α) (r : Fin n → α) : Fin (m+n) → α :=
  Fin.addCases l r

private def trans (P : Program) (st : Fin (P.states+P.states)) (input : InputSymbol)
    (scan : Fin (P.stacks+P.stacks) → Fin (P.alphabet+1)) :
    Action (P.states+P.states) (P.stacks+P.stacks) (P.alphabet+1) :=
  splitIx (fun state =>
    match P.op state input (fun j => unsym (scan (j.castAdd P.stacks))) with
    | .halt b => .halt b
    | .step nextSt d e =>
      .step (nextSt.natAdd P.states) d
        (splitIx (fun j => erase (e j) (scan (j.castAdd P.stacks))) (fun j => pending (e j)))
        (splitIx (fun j => motion (e j)) (fun _ => .stay)))
  (fun nextSt => .step (nextSt.castAdd P.states) .stay
    (splitIx (fun j => commit (scan (j.natAdd P.stacks)) (scan (j.castAdd P.stacks))) (fun _ => 0))
    (fun _ => .stay)) st

def compile (P : Program) : Machine :=
  ⟨P.states+P.states,P.stacks+P.stacks,P.alphabet+1,P.start.castAdd P.states,0,trans P⟩

private def image (s : Store P) : Config (compile P) :=
  ⟨s.state.castAdd P.states,s.inputHead,splitIx (fun j => (s.stack j).length) (fun _ => 0),
   splitIx (fun j => cells (s.stack j)) (fun _ _ => (0 : Fin (P.alphabet+1)))⟩

private theorem image_instr (P : Program) (s : Store P) (w : List Bool) :
    Turing.instruction (compile P) w (image s) =
    match instruction P w s with
    | .halt b => .halt b
    | .step nextSt d e =>
      .step (nextSt.natAdd P.states) d
        (splitIx (fun j => erase (e j) (cells (s.stack j) (s.stack j).length)) (fun j => pending (e j)))
        (splitIx (fun j => motion (e j)) (fun _ => .stay)) := by
  simp [Turing.instruction,compile,trans,image,splitIx,instruction,cells_top,read_sym]

private theorem two_steps (P : Program) (s : Store P) (w : List Bool) :
    next (compile P) w (next (compile P) w (image s)) = image (step P w s) := by
  cases op : instruction P w s with
  | halt b => simp [next,image_instr,op,step]
  | step st d e =>
    simp only [next,image_instr,op,step]
    simp only [Turing.instruction,compile,trans,splitIx,Fin.addCases_right]
    apply Config.ext
    · rfl
    · simp [move,image]
    · funext j
      induction j using Fin.addCases with
      | left j => simpa [image,splitIx,move] using edit_head (e j) (s.stack j)
      | right j => simp [image,splitIx,move]
    · funext j i
      induction j using Fin.addCases with
      | left j =>
        have h := edit_cells (e j) (s.stack j) i
        cases he : e j <;> simp [he,image,compile,splitIx,motion,move,update] at h ⊢ <;> exact h
      | right j =>
        simp [image,compile,splitIx,move]
        exact fun hn he => (hn he).elim

private theorem simulation (P : Program) (w : List Bool) (n : Nat) :
    run (compile P) w (2*n) = image (execute P w n) := by
  induction n with
  | zero =>
    apply Config.ext
    · rfl
    · rfl
    · funext j
      induction j using Fin.addCases <;> simp [run,initial,image,execute,compile,splitIx]
    · funext j i
      induction j using Fin.addCases <;> simp [run,initial,image,execute,compile,splitIx,cells]
  | succ n ih =>
    rw [Nat.mul_succ,run,run,ih]
    exact two_steps _ _ _

theorem compiled_head (P : Program) (w : List Bool) (n : Nat) (j : Fin P.stacks) :
    (run (compile P) w (2*n)).head (j.castAdd P.stacks) = ((execute P w n).stack j).length := by
  simp [simulation,image,splitIx]

theorem compiled_cell (P : Program) (w : List Bool) (n : Nat) (j : Fin P.stacks) (cell : Nat) :
    (run (compile P) w (2*n)).tape (j.castAdd P.stacks) cell =
      contents ((execute P w n).stack j) cell := by
  rw [simulation]
  simp [image,compile,splitIx,contents]

theorem result_compiled (P : Program) (w : List Bool) (n : Nat) (b : Bool)
    (halt : instruction P w (execute P w n) = .halt b) :
    result (compile P) w (2*n) = some b := by
  simp [result,simulation,image_instr,halt]

/-- Targets of the two physical steps implementing one stack instruction.
The first step stores pending stack edits and the second commits them. -/
theorem compiled_destinations (P : Program) (w : List Bool) (n : Nat)
    (emit : Fin (P.states+P.states) → Option Bool) :
    (match Turing.instruction (compile P) w (run (compile P) w (2*n)) with
      | .step q _ _ _ => (emit q).toList
      | .halt _ => []) ++
    (match Turing.instruction (compile P) w (run (compile P) w (2*n+1)) with
      | .step q _ _ _ => (emit q).toList
      | .halt _ => []) =
    match instruction P w (execute P w n) with
    | .step q _ _ => (emit (q.natAdd P.states)).toList ++ (emit (q.castAdd P.states)).toList
    | .halt _ => [] := by
  rw [run,simulation,image_instr]
  cases eq : instruction P w (execute P w n) with
  | halt b => simp [next,image_instr,eq]
  | step q d ed =>
    simp only [next,image_instr,eq]
    simp [Turing.instruction,compile,trans,splitIx]

/-- Entry and exit interface for a subroutine with existing stack data. -/
def executeFrom (P : Program) (w : List Bool) (start : Store P) : Nat → Store P
  | 0 => start
  | t+1 => step P w (executeFrom P w start t)

def machineFrom (P : Program) (w : List Bool) (start : Store P) : Nat → Config (compile P)
  | 0 => image start
  | t+1 => next (compile P) w (machineFrom P w start t)

theorem halt_compiled_from (P : Program) (w : List Bool) (s : Store P) (t : Nat) (b : Bool)
    (halt : instruction P w (executeFrom P w s t) = .halt b) :
    Turing.instruction (compile P) w (machineFrom P w s (2*t)) = .halt b := by
  have sim (n : Nat) : machineFrom P w s (2*n) = image (executeFrom P w s n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Nat.mul_succ,machineFrom,machineFrom,ih]
      exact two_steps _ _ _
  simp [sim,image_instr,halt]

theorem space_compiled (P : Program) (w : List Bool) (s : Nat)
    (bounded : ∀ n j, ((execute P w n).stack j).length ≤ s) :
    Uses (compile P) w (s+2) := by
  intro t j
  have bound (n) (j : Fin (P.stacks+P.stacks)) : (image (execute P w n)).head j ≤ s := by
    induction j using Fin.addCases with
    | left i => simpa [image,splitIx] using bounded n i
    | right i => simp [image,splitIx]
  by_cases even : t = 2*(t/2)
  · rw [even,simulation]
    have := bound (t/2) j
    omega
  · have odd : t = 2*(t/2)+1 := by omega
    rw [odd,run,simulation]
    have head := bound (t/2) j
    unfold next
    split
    · omega
    · rename_i st d writes moves he
      change move (moves j) _ < _
      cases moves j <;> simp [move] <;> omega

end BoundedOne.TuringStacks
