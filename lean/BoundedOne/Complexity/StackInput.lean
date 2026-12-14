import BoundedOne.Complexity.Stacks.StackControl
import BoundedOne.Complexity.TuringInput

/-! Reading a binary numeric field directly from the physical input. The
output is placed on a selected alphabet-3 stack, with the last bit on top.
Symbol 2 remains available to the caller as a delimiter. -/
namespace BoundedOne.StackInput
open StackControl TuringStacks Turing TuringInput

def bit (b : Bool) : Fin 3 := if b then 1 else 0

def setOne (j : Fin m) (e : Edit 3) : Fin m → Edit 3 := fun i => if i=j then e else .keep

private def tag (allowed : Bool) : Fin 5 := if allowed then 0 else 1
private def finish (answer : Bool) : Fin 5 := if answer then 3 else 4

def loadNat (j : Fin m) : Routine m 3 where
  states := 5
  start := 0
  op pc char _ :=
    if pc == 3 then .halt true else if pc == 4 then .halt false else
    match char with
    | .bit d =>
      if pc == 2 then .step (tag d) .right (setOne j (.push (bit d)))
      else if d then .step 2 .right (fun _ => .keep)
      else .step (finish (pc == 0)) .right (fun _ => .keep)
    | _ => .halt false

def packet : List Bool → List Bool
  | [] => [false]
  | b::bs => true::b::packet bs

def digits (n : Nat) : List Bool :=
  if h : n=0 then [] else (n%2 == 1)::digits (n/2)
termination_by n
decreasing_by omega

theorem packet_digits (n : Nat) : packet (digits n) = natWord n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digits,natWord]
    split
    · rfl
    · next nonzero => simp [packet,ih (n/2) (by omega)]

def lastBit : Bool → List Bool → Bool
  | b,[] => b
  | _,b::bs => lastBit b bs

theorem digits_canonical (n : Nat) (b : Bool) (hn : n=0 → b=true) :
    lastBit b (digits n) = true := by
  induction n using Nat.strongRecOn generalizing b with
  | ind n ih =>
    rw [digits]
    split
    · next eq => exact hn eq
    · next nz =>
      apply ih (n/2) (by omega) (n%2 == 1)
      intro eq; simp; omega

private def withStack (stacks : Fin m → List (Fin 3)) (j : Fin m) (w : List (Fin 3)) :
    Fin m → List (Fin 3) := fun i => if i=j then w else stacks i

private def push (s : Fin m → List (Fin 3)) (j : Fin m) (b : Bool) :=
  withStack s j (bit b :: s j)

def loaded (s : Fin m → List (Fin 3)) (j : Fin m) (v : List Bool) :=
  withStack s j (v.reverse.map bit ++ s j)

private theorem loaded_push (s : Fin m → List (Fin 3)) (j : Fin m) (b : Bool) (v : List Bool) :
    loaded (push s j b) j v = loaded s j (b::v) := by
  funext i
  by_cases h : i=j <;> simp [loaded,push,withStack,h]

private theorem read_here (pre post : List Bool) (b : Bool) :
    readInput (pre ++ b::post) (pre.length+1) = .bit b := by
  simp [readInput]

private theorem fits_at (pre post : List Bool) (s : Fin m → List (Fin 3)) (g : Nat)
    (fit : ∀ i, (s i).length ≤ g) :
    Memory.fits ⟨pre.length+1,s⟩ (pre++post) g := by
  exact ⟨by simp <;> omega,fit⟩

private theorem move_keep (w : List Bool) (i : Nat) (s : Fin m → List (Fin 3))
    (h : i < w.length+1) :
    update w ⟨i,s⟩ .right (fun _ => .keep) = ⟨i+1,s⟩ := by
  simp [update,move,edited,Nat.min_eq_left (by omega : i+1 ≤ w.length+1)]

private theorem move_push (w : List Bool) (i : Nat) (s : Fin m → List (Fin 3))
    (h : i < w.length+1) (j : Fin m) (b : Bool) :
    update w ⟨i,s⟩ .right (setOne j (.push (bit b))) = ⟨i+1,push s j b⟩ := by
  simp [update,move,Nat.min_eq_left (by omega : i+1 ≤ w.length+1)]
  funext l
  by_cases eq : l=j <;> simp [setOne,push,withStack,eq,edited]

/-- Takes one continuation bit per digit and one terminal bit. Reading
    a noncanonical trailing high zero yields a false return. -/
theorem packet_exec (j : Fin m) (v pre post : List Bool) (b : Bool)
    (s : Fin m → List (Fin 3)) (budget : Nat)
    (fit : ∀ i, (s i).length+v.length ≤ budget) :
    Exec (loadNat j) (pre++(packet v ++ post)) budget (tag b) ⟨pre.length+1,s⟩
      ⟨pre.length+(packet v).length+1,loaded s j v⟩ (lastBit b v) := by
  induction v generalizing b s pre with
  | nil =>
    have eqS : loaded s j [] = s := by funext i; by_cases h : i=j <;> simp [loaded,withStack,h]
    rw [eqS]
    change Exec _ (pre++false::post) _ _ _ ⟨pre.length+1+1,s⟩ b
    apply Exec.step (st := finish b) (d := .right) (ed := fun _ => .keep)
      (fits_at _ _ _ _ (fun i => by simpa using fit i))
    · cases b <;> simp [obs,loadNat,tag,finish,read_here]
    · rw [move_keep _ _ _ (by simp <;> omega)]
      apply Exec.halt ⟨by simp <;> omega, fun i => by simpa using fit i⟩
      cases b <;> simp [obs,loadNat,finish]
  | cons x xs ih =>
    let rest := packet xs ++ post
    let w := pre ++ true::x::rest
    have base : ∀ i, (s i).length ≤ budget := by intro i; have := fit i; simp at this; omega
    change Exec _ w _ _ _ _ _
    apply Exec.step (st := (2 : Fin 5)) (d := .right) (ed := fun _ => .keep) ⟨by dsimp [w]; simp <;> omega,base⟩
    · cases b <;> simp [obs,w,loadNat,tag,read_here]
    · rw [move_keep _ _ _ (by dsimp [w]; simp <;> omega)]
      apply Exec.step (st := tag x) (d := .right) (ed := setOne j (.push (bit x)))
        ⟨by dsimp [w]; simp <;> omega,base⟩
      · have hread : readInput w (pre.length+1+1) = .bit x := by
          simpa [w,List.append_assoc] using read_here (pre++[true]) rest x
        simp [obs,loadNat,hread]
      · rw [move_push _ _ _ (by dsimp [w]; simp <;> omega)]
        have room : ∀ i, ((push s j x) i).length+xs.length ≤ budget := by
          intro i
          have hi := fit i
          by_cases eq : i=j <;> simp [push,withStack,eq] at * <;> omega
        have tailRun := ih (pre++[true,x]) x (push s j x) room
        simp only [List.length_append,List.length_cons,List.length_nil,List.cons_append,List.nil_append,
              List.append_assoc,packet,lastBit,loaded_push,w,rest] at tailRun ⊢
        rw [show pre.length+1+1+1 = pre.length+(0+1+1)+1 by omega,
          show pre.length+((packet xs).length+1+1)+1 =
            pre.length+(0+1+1)+(packet xs).length+1 by omega]
        exact tailRun

theorem loadNat_exec (j : Fin m) (n : Nat) (pre post : List Bool) (s : Fin m → List (Fin 3))
    (budget : Nat) (fit : ∀ i, (s i).length+(digits n).length ≤ budget) :
    Exec (loadNat j) (pre++(natWord n ++ post)) budget (loadNat j).start ⟨pre.length+1,s⟩
      ⟨pre.length+(natWord n).length+1,loaded s j (digits n)⟩ true := by
  have valid := digits_canonical n true (fun _ => rfl)
  simpa [packet_digits,valid,tag,loadNat] using packet_exec j (digits n) pre post true s budget fit

end BoundedOne.StackInput
