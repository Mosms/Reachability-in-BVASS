import BoundedOne.Complexity.Stacks.StackLoops

/-! Uniform initialization of the padded-board search. Starting with empty
stacks, repeated physical scans create w=n+1, k=256*w², L=(2*w+1)*k.
The six outputs are width, slot count, unary depth, source, sink, and the
exclusive vertex bound. Numeric words are least-significant bit first.
The final two scratch stacks are empty. -/
namespace BoundedOne.StackInit
open StackControl StackLoops
set_option maxRecDepth 3000

abbrev Stack := List (Fin 3)
private abbrev R := Routine 8 3

def bank (wd slots pad a b : Nat) : Memory 8 3 :=
  ⟨0, fun j => match j.val with
    | 0 => List.replicate wd 1
    | 1 => List.replicate slots 1
    | 2 => List.replicate (pad+1) 1
    | 3 => List.replicate (pad+1) 0
    | 4 => List.replicate pad 0 ++ [1]
    | 5 => List.replicate (pad+1) 0 ++ [1]
    | 6 => List.replicate a 1
    | _ => List.replicate b 1⟩

private theorem cases8 (i : Fin 8) :
    i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by
  rcases i with ⟨i,hi⟩
  simp [Fin.ext_iff]
  omega

macro "byPort" i:ident : tactic =>
  `(tactic| rcases cases8 $i with h|h|h|h|h|h|h|h <;> subst $i)

@[local simp] private theorem port3 : (3 : Fin 8).val = 3 := rfl
@[local simp] private theorem port4 : (4 : Fin 8).val = 4 := rfl
@[local simp] private theorem port5 : (5 : Fin 8).val = 5 := rfl
@[local simp] private theorem port6 : (6 : Fin 8).val = 6 := rfl
@[local simp] private theorem port7 : (7 : Fin 8).val = 7 := rfl

private theorem fit (w : List Bool) (hw : wd≤B) (hk : slots≤B) (hp : pad+2≤B)
    (ha : a≤B) (hb : b≤B) : (bank wd slots pad a b).fits w B := by
  refine ⟨by simp [bank],?_⟩
  intro i; byPort i <;> simp [bank] <;> omega

private def widthMask : Mask 8 3 := fun i => if i=0 || i=6 then some 1 else none
private def slotMask : Mask 8 3 := fun i => if i=1 || i=7 then some 1 else none
private def padMask : Mask 8 3 := fun i =>
  if i=2 then some 1 else if i=3 || i=4 || i=5 then some 0 else none

private theorem widths : pushed widthMask n (bank wd slots pad a b).stack =
    (bank (n+wd) slots pad (n+a) b).stack := by
  funext i; byPort i <;> simp [pushed,bank,widthMask]

private theorem slots' : pushed slotMask n (bank wd slots pad a b).stack =
    (bank wd (n+slots) pad a (n+b)).stack := by
  funext i; byPort i <;> simp [pushed,bank,slotMask]

private theorem pads : pushed padMask n (bank wd slots pad a b).stack =
    (bank wd slots (n+pad) a b).stack := by
  funext i; byPort i <;> simp [pushed,bank,padMask,←List.append_assoc,Nat.add_assoc]

private theorem popA : popped (bank wd slots pad (a+1) b) 6 = bank wd slots pad a b := by

  simp only [popped,bank,Memory.mk.injEq,true_and]
  funext i; byPort i <;> simp [List.replicate_succ]

private theorem popB : popped (bank wd slots pad a (b+1)) 7 = bank wd slots pad a b := by
  simp only [popped,bank,Memory.mk.injEq,true_and]
  funext i; byPort i <;> simp [List.replicate_succ]

private def seed₁ : Mask 8 3 := fun i =>
  if i=2 || i=4 || i=5 then some 1 else if i=3 then some 0 else none
private def seed₂ : Mask 8 3 := fun i => if i=5 then some 0 else none

private def seed : R := seq (once seed₁) (once seed₂)

private theorem seeded : pushed seed₂ 1 (pushed seed₁ 1 (fun _ => [])) =
    (bank 0 0 0 0 0).stack := by
  funext i; byPort i <;> decide

private theorem seed_run (w : List Bool) (cap : 2 ≤ B) :
    Exec seed w B seed.start empty (bank 0 0 0 0 0) true := by
  have first (i : Fin 8) : (pushed seed₁ 1 (fun _ => []) i).length ≤ B := by
    byPort i <;> simp [pushed,seed₁] <;> omega
  have last (i : Fin 8) : (pushed seed₂ 1 (pushed seed₁ 1 (fun _ => [])) i).length ≤ B := by
    rw [seeded]; exact (fit w (by omega) (by omega) (by omega) (by omega) (by omega)).2 i
  exact seq_runs (once_run seed₁ w _ 0 (by simp) first)
    (by change Exec _ _ _ _ _ ⟨0,(bank 0 0 0 0 0).stack⟩ true; simpa only [seeded] using once_run seed₂ w _ 0 (by simp) last)

private abbrev newSlots : R := copies (widthCopies slotMask) 256
private abbrev fillSlots : R := loop 6 newSlots

private theorem slots_body (w : List Bool) (n : Nat)
    (hw : wd≤B) (hk : n*(w.length+1)+slots ≤ B) (hz : pad+2≤B)
    (ha : a≤B) (hb : n*(w.length+1)+b ≤ B) :
    Exec (copies (widthCopies slotMask) n) w B (copies (widthCopies slotMask) n).start
      (bank wd slots pad a b) (bank wd (n*(w.length+1)+slots) pad a (n*(w.length+1)+b)) true := by
  let q := w.length+1
  let f := fun j => bank wd (j*q+slots) pad a (j*q+b)
  have safe (j : Nat) (hj : j≤n) : (f j).fits w B := by
    have h := Nat.mul_le_mul_right q hj
    exact fit w hw (by dsimp [q] at h ⊢; omega) hz ha (by dsimp [q] at h ⊢; omega)
  have run := copies_run (widthCopies slotMask) n f (safe n (by omega)) (by
    intro j hj
    have eq : pushed slotMask q (f j).stack = (f (j+1)).stack := by
      simp only [f,slots',Nat.succ_mul,Nat.add_comm,Nat.add_left_comm]
    have free : ∀ i,(pushed slotMask q (f j).stack i).length≤B := by rw [eq]; exact (safe _ (by omega)).2
    have result := width_run slotMask w (f j).stack free
    rw [show pushed slotMask (w.length+1) (f j).stack = (f (j+1)).stack from eq] at result
    exact result)
  simpa only [f,Nat.zero_mul,Nat.zero_add,q] using run

private theorem slots_iters (w : List Bool) (rem : Nat) (slots b : Nat)
    (hw : wd≤B) (hk : rem*(256*(w.length+1))+slots ≤ B) (hz : pad+2≤B) (ha : rem≤B)
    (hb : rem*(256*(w.length+1))+b ≤ B) :
    Iterations 6 newSlots w B (bank wd slots pad rem b)
      (bank wd (rem*(256*(w.length+1))+slots) pad 0 (rem*(256*(w.length+1))+b)) := by
  let chunk := 256*(w.length+1)
  induction rem generalizing slots b with
  | zero => simp only [Nat.zero_mul,Nat.zero_add]; exact .done (pop_empty 6 _ (fit w hw (by simpa using hk) hz ha (by simpa using hb)) rfl)
  | succ n ih =>
    rw [Nat.succ_mul] at hk hb ⊢
    have frame := fit w hw (by omega : slots≤B) hz ha (by omega : b≤B)
    have take := pop_some 6 (bank wd slots pad (n+1) b) frame (by change List.replicate (n+1) (1:Fin 3) ≠ []; simp)
    rw [popA] at take
    have batch := slots_body w 256 hw (by omega : chunk+slots≤B) hz (by omega : n≤B) (by omega : chunk+b≤B)
    have next := ih (chunk+slots) (chunk+b) (by dsimp [chunk]; omega) (by omega) (by dsimp [chunk]; omega)
    apply Iterations.more take batch
    simpa [chunk,Nat.add_assoc] using next

private abbrev addPads : R := seq (once padMask) (copies (widthCopies padMask) 2)
private abbrev fillPads : R := loop 7 addPads

private theorem pad_body (w : List Bool) (n : Nat)
    (hw : wd≤B) (hk : slots≤B) (hz : n*(w.length+1)+pad+2 ≤ B) (ha : a≤B) (hb : b≤B) :
    Exec (copies (widthCopies padMask) n) w B (copies (widthCopies padMask) n).start
      (bank wd slots pad a b) (bank wd slots (n*(w.length+1)+pad) a b) true := by
  let q := w.length+1
  let f := fun j => bank wd slots (j*q+pad) a b
  have safe (j : Nat) (hj : j≤n) : (f j).fits w B := by
    have h := Nat.mul_le_mul_right q hj
    exact fit w hw hk (by dsimp [q] at h ⊢; omega) ha hb
  have run := copies_run (widthCopies padMask) n f (safe n (by omega)) (by
    intro j hj
    have eq : pushed padMask q (f j).stack = (f (j+1)).stack := by
      simp only [f,pads,Nat.succ_mul,Nat.add_comm,Nat.add_left_comm]
    have free : ∀ i,(pushed padMask q (f j).stack i).length≤B := by rw [eq]; exact (safe _ (by omega)).2
    have result := width_run padMask w (f j).stack free
    rw [show pushed padMask (w.length+1) (f j).stack = (f (j+1)).stack from eq] at result
    exact result)
  simpa only [f,Nat.zero_mul,Nat.zero_add,q] using run

private theorem pad_iters (w : List Bool) (rem pad : Nat)
    (hw : wd≤B) (hk : slots≤B) (hz : rem*(2*(w.length+1)+1)+pad+2≤B)
    (ha : a≤B) (hb : rem≤B) :
    Iterations 7 addPads w B (bank wd slots pad a rem)
      (bank wd slots (rem*(2*(w.length+1)+1)+pad) a 0) := by
  let chunk := 2*(w.length+1)+1
  induction rem generalizing pad with
  | zero => simp only [Nat.zero_mul,Nat.zero_add]; exact .done (pop_empty 7 _ (fit w hw hk (by simpa using hz) ha hb) rfl)
  | succ n ih =>
    rw [Nat.succ_mul] at hz ⊢
    have frame := fit w hw hk (by omega : pad+2≤B) ha hb
    have take := pop_some 7 (bank wd slots pad a (n+1)) frame (by change List.replicate (n+1) (1:Fin 3) ≠ []; simp)
    rw [popB] at take
    have free := (fit w hw hk (by omega : 1+pad+2≤B) ha (by omega : n≤B)).2
    have inc := once_run padMask w (bank wd slots pad a n).stack 0 (by simp)
      (by rw [pads]; exact free)
    rw [pads] at inc
    have doub := pad_body w 2 hw hk (by omega : 2*(w.length+1)+(1+pad)+2≤B) ha (by omega : n≤B)
    have batch := seq_runs inc doub
    have more := ih (chunk+pad) (by dsimp [chunk]; omega) (by omega)
    have eq : 2*(w.length+1)+(1+pad) = chunk+pad := by dsimp [chunk]; omega
    rw [eq] at batch
    apply Iterations.more take batch
    simpa [chunk,Nat.add_assoc] using more

def routine : R := seq seed (seq (widthCopies widthMask) (seq fillSlots fillPads))

def wd (w : List Bool) := w.length+1
def count (w : List Bool) := 256*(wd w)^2
def length (w : List Bool) := (2*wd w+1)*count w
def budget (w : List Bool) := wd w + count w + length w + 2

/-- Fields 0..5 are respectively unary w, unary k, unary L+1, the
all-zero source, the sink 2^L, and the bound 2^(L+1). Fields 6,7 are
scratch and are empty at return. The input head is back on its left marker. -/
theorem runs (w : List Bool) : Exec routine w (budget w) routine.start empty
    (bank (wd w) (count w) (length w) 0 0) true := by
  let B := budget w
  have u : wd w ≤ B := by dsimp [B,budget]; omega
  have k : count w ≤ B := by dsimp [B,budget]; omega
  have l : length w+2 ≤ B := by dsimp [B,budget]; omega
  have small : 2 ≤ B := by omega
  have eqCount : wd w*(256*(w.length+1)) = count w := by simp [count,wd,Nat.pow_two,Nat.mul_left_comm]
  have eqLength : count w*(2*(w.length+1)+1) = length w := Nat.mul_comm _ _
  have widthCap := (fit w u (by omega : 0≤B) (by omega : 0+2≤B) u (by omega : 0≤B)).2
  have beginWidth := width_run widthMask w (bank 0 0 0 0 0).stack (B:=B) (by
    rw [widths]; simpa [wd] using widthCap)
  rw [widths] at beginWidth
  have slots := loop_runs (slots_iters w (wd w) 0 0 u (by simpa [eqCount] using k)
      (by omega : 0+2≤B) u (by simpa [eqCount] using k))
  have padsRun := loop_runs (pad_iters w (count w) 0 u k (by simpa [eqLength] using l)
      (by omega : 0≤B) k)
  simp only [eqCount,eqLength,Nat.add_zero] at slots padsRun beginWidth
  exact seq_runs (seed_run w small) (seq_runs beginWidth (seq_runs slots padsRun))

end BoundedOne.StackInit
