import BoundedOne.Complexity.Stacks.StackControl

/-! Counted repetitions and input-length loops for initialization. A scan
starts and finishes on the left endmarker and pushes on each of the
input's n+1 positions (the left endmarker and n data symbols). -/
namespace BoundedOne.StackLoops
open StackControl TuringStacks Turing

def seqNet (R S : Routine m a) : Network m a :=
  ⟨2,0,fun i => if i=0 then R else S,
    fun i b => if i=0 then .go 1 else .halt b⟩

def seq (R S : Routine m a) := link (seqNet R S)

theorem seq_runs (h₁ : Exec R w B R.start u v b₁) (h₂ : Exec S w B S.start v z b₂) :
    Exec (seq R S) w B (seq R S).start u z b₂ := by
  have f₁ : Flow (seqNet R S) w B (1 : Fin 2) v z b₂ :=
    Flow.halt (ret:=b₂) (by simpa [seqNet] using h₂) (by simp [seqNet])
  have f₀ : Flow (seqNet R S) w B (0 : Fin 2) u z b₂ :=
    Flow.go (ret:=b₁) (by simpa [seqNet] using h₁) (by simp [seqNet]) f₁
  exact f₀.run

def skip (m a : Nat) : Routine m a := ⟨1,0,fun _ _ _ => .halt true⟩

def copies (r : Routine m a) : Nat → Routine m a
  | 0 => skip m a
  | n+1 => seq r (copies r n)

theorem copies_run (r : Routine m a) (n : Nat) (family : Nat → Memory m a)
    (fit : (family n).fits w B)
    (each : ∀ j, j<n → Exec r w B r.start (family j) (family (j+1)) true) :
    Exec (copies r n) w B (copies r n).start (family 0) (family n) true := by
  induction n generalizing family with
  | zero => exact .halt fit rfl
  | succ n ih =>
    apply seq_runs (each 0 (by omega))
    apply ih (fun j => family (j+1)) fit
    intro j lim
    exact each (j+1) (by omega)

def popOne (src : Fin m) (a : Nat) : Routine m a where
  states := 2
  start := 0
  op pc _ tops := if pc=1 then .halt true else
    match tops src with
    | none => .halt false
    | some _ => .step 1 .stay (fun j => if j=src then .pop else .keep)

def loopNet (src : Fin m) (body : Routine m a) : Network m a :=
  ⟨2,0,fun i => if i=0 then popOne src a else body,
    fun i b => if i=0 then (if b then .go 1 else .halt true) else .go 0⟩

def loop (src : Fin m) (body : Routine m a) := link (loopNet src body)

inductive Iterations (src : Fin m) (body : Routine m a) (w : List Bool) (B : Nat) :
    Memory m a → Memory m a → Prop
  | done : Exec (popOne src a) w B (popOne src a).start mem mem false → Iterations src body w B mem mem
  | more : Exec (popOne src a) w B (popOne src a).start mem afterPop true →
      Exec body w B body.start afterPop bodyOut true →
      Iterations src body w B bodyOut dst → Iterations src body w B mem dst

theorem loop_runs (h : Iterations src body w B start finish) :
    Exec (loop src body) w B (loop src body).start start finish true := by
  suffices hf : Flow (loopNet src body) w B (0 : Fin 2) start finish true from hf.run
  induction h with
  | done empty => exact .halt (ret:=false) (by simpa [loopNet] using empty) (by simp [loopNet])
  | more popped did _ tail =>
    have last : Flow (loopNet src body) w B (1 : Fin 2) _ _ true :=
      .go (ret:=true) (by simpa [loopNet] using did) (by simp [loopNet]) tail
    exact .go (ret:=true) (by simpa [loopNet] using popped) (by simp [loopNet]) last

theorem pop_empty (src : Fin m) (mem : Memory m a) (fit : mem.fits w B) (h : mem.stack src=[]) :
    Exec (popOne src a) w B (popOne src a).start mem mem false := by
  exact .halt fit (by simp [obs,popOne,h])

def popped (mem : Memory m a) (src : Fin m) : Memory m a :=
  ⟨mem.inputHead,fun i => if i=src then (mem.stack i).tail else mem.stack i⟩

theorem pop_some (src : Fin m) (mem : Memory m a) (fit : mem.fits w B) (h : mem.stack src≠[]) :
    Exec (popOne src a) w B (popOne src a).start mem (popped mem src) true := by
  apply Exec.step (st := (1 : Fin 2)) (d := .stay)
    (ed := fun i => if i=src then .pop else .keep) fit
  · cases hs : mem.stack src with
    | nil => contradiction
    | cons x xs => simp [obs,popOne,hs]
  · have e : update w mem .stay (fun i => if i=src then .pop else .keep) = popped mem src := by
      simp only [update,popped,move,Nat.min_eq_left fit.1,Memory.mk.injEq,true_and]
      funext i
      by_cases he : i=src <;> simp [he,edited]
    rw [e]
    apply Exec.halt (mem:=popped mem src) ⟨fit.1,?_⟩ (by simp [obs,popOne])
    intro i
    have bound := fit.2 i
    by_cases eq : i=src <;> simp [popped,eq,List.length_tail] at * <;> omega

abbrev Mask (m a : Nat) := Fin m → Option (Fin a)

def pushed (mask : Mask m a) (n : Nat) (s : Fin m → List (Fin a)) (j : Fin m) :=
  match mask j with
  | none => s j
  | some x => List.replicate n x ++ s j

private theorem push_zero (mask : Mask m a) (s : Fin m → List (Fin a)) : pushed mask 0 s = s := by
  funext i; cases h : mask i <;> simp [pushed,h]

theorem push_sum (mask : Mask m a) (i j : Nat) (s : Fin m → List (Fin a)) :
    pushed mask i (pushed mask j s) = pushed mask (i+j) s := by
  funext x; cases h : mask x <;> simp [pushed,h,←List.append_assoc]

private def edits (mask : Mask m a) (i : Fin m) : Edit a :=
  match mask i with | some x => .push x | none => .keep

private theorem edit_push (mask : Mask m a) (s : Fin m → List (Fin a)) (j : Fin m) :
    edited (edits mask j) (s j) = pushed mask 1 s j := by
  cases h : mask j <;> simp [edits,pushed,h,edited]

def once (mask : Mask m a) : Routine m a :=
  ⟨2,0,fun pc _ _ => if pc=0 then .step 1 .stay (edits mask) else .halt true⟩

theorem once_run (mask : Mask m a) (w : List Bool) (s : Fin m → List (Fin a)) (i : Nat)
    (head : i≤w.length+1) (room : ∀ j,(pushed mask 1 s j).length≤B) :
    Exec (once mask) w B (once mask).start ⟨i,s⟩ ⟨i,pushed mask 1 s⟩ true := by
  have fit (j) : (s j).length ≤ B := by
    have := room j; cases h : mask j <;> simp [pushed,h] at * <;> omega
  apply Exec.step (st := (1:Fin 2)) (d := .stay) (ed := edits mask) ⟨head,fit⟩ (by simp [obs,once])
  have eq : update w ⟨i,s⟩ .stay (edits mask) = ⟨i,pushed mask 1 s⟩ := by
    simp [update,move,Nat.min_eq_left head,edit_push]
  rw [eq]
  exact .halt ⟨head,room⟩ (by simp [obs,once])

def widthCopies (mask : Mask m a) : Routine m a where
  states := 2
  start := 0
  op pc char _ :=
    if pc=0 then
      match char with
      | .rightEnd => .step 1 .stay (fun _ => .keep)
      | _ => .step 0 .right (edits mask)
    else match char with
      | .leftEnd => .halt true
      | _ => .step 1 .left (fun _ => .keep)

private theorem rewind (mask : Mask m a) (w : List Bool) (s : Fin m → List (Fin a)) (i : Nat)
    (fit : ∀ j,(s j).length ≤ B) (position : i ≤ w.length+1) :
    Exec (widthCopies mask) w B (1 : Fin 2) ⟨i,s⟩ ⟨0,s⟩ true := by
  induction i with
  | zero => exact .halt ⟨by omega,fit⟩ (by simp [obs,widthCopies,readInput])
  | succ i ih =>
    apply Exec.step (st := (1 : Fin 2)) (d := .left) (ed := fun _ => .keep) ⟨position,fit⟩
    · simp [obs,widthCopies,readInput]
      cases w[i]? <;> rfl
    · simpa [update,move,edited,Nat.min_eq_left (by omega : i ≤ w.length+1)] using ih (by omega)

private theorem advance (mask : Mask m a) (w : List Bool) (s : Fin m → List (Fin a)) (n : Nat)
    (room : ∀ j, (pushed mask (w.length+1) s j).length ≤ B) (pos : n ≤ w.length+1) :
    Exec (widthCopies mask) w B (0 : Fin 2)
      ⟨n,pushed mask n s⟩ ⟨0,pushed mask (w.length+1) s⟩ true := by
  have fit (j) : (pushed mask n s j).length ≤ B := by
    have h := room j; cases eq : mask j <;> simp [pushed,eq] at * <;> omega
  by_cases done : n=w.length+1
  · subst n
    apply Exec.step (st := (1 : Fin 2)) (d := .stay) (ed := fun _ => .keep) ⟨pos,fit⟩
    · simp [obs,widthCopies,readInput]
    · simpa [update,move,edited] using rewind mask w _ (w.length+1) room (by omega)
  · have more : n<w.length+1 := by omega
    apply Exec.step (st := (0 : Fin 2)) (d := .right) (ed := edits mask) ⟨pos,fit⟩
    · cases n with
      | zero => simp [obs,widthCopies,readInput]
      | succ n =>
        simp [obs,widthCopies,readInput,List.getElem?_eq_getElem (show n<w.length by omega)]
    · have e : update w ⟨n,pushed mask n s⟩ .right (edits mask) = ⟨n+1,pushed mask (n+1) s⟩ := by
        simp only [update,move,Nat.min_eq_left (by omega : n+1 ≤ w.length+1),Memory.mk.injEq,true_and]
        funext j
        rw [edit_push,congrFun (push_sum mask 1 n s) j,Nat.add_comm]
      rw [e]
      exact advance mask w s (n+1) room (by omega)
termination_by w.length+1-n

theorem width_run (mask : Mask m a) (w : List Bool) (s : Fin m → List (Fin a))
    (room : ∀ j, (pushed mask (w.length+1) s j).length ≤ B) :
    Exec (widthCopies mask) w B (widthCopies mask).start ⟨0,s⟩ ⟨0,pushed mask (w.length+1) s⟩ true := by
  change Exec (widthCopies mask) w B (0 : Fin 2) _ _ _
  simpa only [push_zero] using advance mask w s 0 room (by omega)

end BoundedOne.StackLoops
