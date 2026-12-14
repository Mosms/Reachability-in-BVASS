import Std

/-! Deterministic multitape Turing machines with a read-only endmarked
binary input tape and left-bounded work tapes. The transition table is a
function on finite types and reads only the symbols under the heads. -/
namespace BoundedOne.Turing

inductive Move | left | stay | right deriving DecidableEq, Repr
inductive InputSymbol | leftEnd | bit (b : Bool) | rightEnd deriving DecidableEq, Repr

inductive Action (q m a : Nat)
  | halt (answer : Bool)
  | step (state : Fin q) (input : Move) (writes : Fin m → Fin a) (moves : Fin m → Move)

structure Machine where
  states : Nat
  tapes : Nat
  alphabet : Nat
  start : Fin states
  blank : Fin alphabet
  transition : Fin states → InputSymbol → (Fin tapes → Fin alphabet) → Action states tapes alphabet

@[ext] structure Config (M : Machine) where
  state : Fin M.states
  inputHead : Nat
  head : Fin M.tapes → Nat
  tape : Fin M.tapes → Nat → Fin M.alphabet

def move (d : Move) (i : Nat) : Nat :=
  match d with | .left => i-1 | .stay => i | .right => i+1

def readInput (w : List Bool) : Nat → InputSymbol
  | 0 => .leftEnd
  | i+1 => ((w[i]?).map InputSymbol.bit).getD .rightEnd

def initial (M : Machine) : Config M :=
  ⟨M.start, 0, fun _ => 0, fun _ _ => M.blank⟩

def instruction (M : Machine) (w : List Bool) (c : Config M) :=
  M.transition c.state (readInput w c.inputHead) (fun j => c.tape j (c.head j))

def next (M : Machine) (w : List Bool) (c : Config M) : Config M :=
  match instruction M w c with
  | .halt _ => c
  | .step s d writes moves =>
    ⟨s, min (move d c.inputHead) (w.length+1), fun j => move (moves j) (c.head j),
     fun j i => if i = c.head j then writes j else c.tape j i⟩

def run (M : Machine) (w : List Bool) : Nat → Config M
  | 0 => initial M
  | n+1 => next M w (run M w n)

def result (M : Machine) (w : List Bool) (n : Nat) : Option Bool :=
  match instruction M w (run M w n) with | .halt b => some b | .step .. => none

/-- Every tape head visits at most the first s cells of its work tape.
    The machine has a fixed finite number of work tapes. -/
def Uses (M : Machine) (w : List Bool) (s : Nat) : Prop :=
  ∀ t j, (run M w t).head j < s

abbrev Language := List Bool → Prop

def Decides (M : Machine) (L : Language) : Prop :=
  ∀ w, ∃ n answer, result M w n = some answer ∧ (answer = true ↔ L w)

def PSPACE (L : Language) : Prop :=
  ∃ (M : Machine) (c d : Nat), Decides M L ∧
    ∀ w, Uses M w (c*(w.length+1)^d)

theorem stops_once (h : result M w n = some b) :
    run M w (n+t) = run M w n := by
  have halt : instruction M w (run M w n) = .halt b := by
    unfold result at h
    cases hi : instruction M w (run M w n) with
    | halt a => simpa [hi] using h
    | step => simp [hi] at h
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Nat.add_succ, run, ih]
    simp [next, halt]

theorem result_unique (ha : result M w n = some a) (hb : result M w m = some b) : a = b := by
  have first := stops_once (t := m) ha
  have second := stops_once (t := n) hb
  rw [Nat.add_comm m n] at second
  have same := first.symm.trans second
  unfold result at ha hb
  rw [same] at ha
  exact Option.some.inj (ha.symm.trans hb)

theorem bound_of_invariant {I : Config M → Prop} (start : I (initial M))
    (step : ∀ c, I c → I (next M w c)) (heads : ∀ c, I c → ∀ j, c.head j < s) :
    Uses M w s := by
  have all (n) : I (run M w n) := by
    induction n with
    | zero => exact start
    | succ n ih => exact step _ ih
  exact fun n => heads _ (all n)

end BoundedOne.Turing
