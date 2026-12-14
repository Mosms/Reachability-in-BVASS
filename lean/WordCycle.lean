import WordOps
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}

variable {s : Bank m} {j a r : Fin m}

def cycle (p : Cmd m) (j a r : Fin m) :=
  Cmd.seq (Cmd.seq (Cmd.seq p (clear j)) (WordProgram.move r j)) (WordProgram.pop a)

def frame (s : Bank m) (j a : Fin m) (x y : Word) := put (put s j x) a y

theorem cycle_run (ja : j ≠ a) (jr : j ≠ r) (ar : a ≠ r) (sr : s r = [])
    (h : Run p (frame s j a x y) u (put (frame s j a x y) r z.reverse)) :
    Run (cycle p j a r) (frame s j a x y) (u+x.length+z.length+1)
      (frame s j a z y.tail) := by
  have t := Run.seq (Run.seq (Run.seq h (clear_run j _))
    (move_run r j jr.symm _)) (pop_run a _)
  have e : frame s j a x y j = x := by simp [frame,put,ja]
  have l : frame s j a x y a = y := put_self ..
  simp only [put_self,put_other _ jr,put_other _ jr.symm,put_other _ ja.symm,
    put_other _ ar,e,l,List.reverse_reverse,List.length_reverse,List.append_nil] at t
  have out : put (put (put (put (put (frame s j a x y) r z.reverse) j []) r []) j z) a y.tail =
      frame s j a z y.tail := by
    funext i
    by_cases h : i = a
    · subst i; simp [frame,put]
    by_cases k : i = j
    · subst i; simp [frame,put,h]
    by_cases v : i = r
    · subst i; simp [frame,put,sr,h,k]
    simp [frame,put,h,k,v]
  rw [out] at t
  exact t

abbrev Tick (f : X → Word) := {p : X × Nat // p.2 < (f p.1).length}

def now (p : Tick f) := p.val.1
def index (p : Tick f) := p.val.2

def localEnv (G : I → X → Word) (f : X → Word) (acc : X → Nat → Word) :=
  extend (extend (fun i (p : Tick f) => G i (now p)) (fun p => acc (now p) (index p)))
    (fun p => (f (now p)).drop (index p))

def nextValue {f : X → Word} (acc : X → Nat → Word) (p : Tick f) := acc (now p) (index p+1)

def tickSize (n : X → Nat) {f : X → Word} (p : Tick f) := n (now p)

end AckermannBVASS.ClockTM
