import WordArray
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}

def bits (w : Bits) : Word := w.map symbol
structure BB (W : World) (w : W → Bits) : Prop where
  len : NB W (fun x => (w x).length)
  code : WB W (fun x => bits (w x))

theorem BB.pull (h : BB W w) (p : Sub V W) : BB V (fun y => w (p y)) :=
  ⟨h.len.pull p,p.lift h.code⟩

theorem BB.head (h : BB W w) (b : Bool) : PB W (fun x => (w x).head? = some b) := by
  apply (Build.ifTop (fun z => z == some (symbol b)) h.code (Build.const [0]) (Build.const [])).ext
  intro x
  cases e : w x with
  | nil => simp [flag,bits,e]
  | cons a l => cases a <;> cases b <;> simp [flag,bits,e,symbol] <;> decide

theorem BB.drop (h : BB W w) (t : NB W a) : BB W (fun x => (w x).drop (a x)) := by
  constructor
  · simpa only [List.length_drop] using h.len.sub t
  let f := fun x => unary (a x)
  let v := fun x i => bits ((w x).drop i)
  let p := forget W f v
  have cur : Build (tickSize W.size) (localEnv W.env f v) (fun y => v (now y) (index y)) := by
    apply Build.var (G := localEnv W.env f v) (some none)
    apply (h.len.pull p).small.smaller
    intro y
    change (bits ((w (p y)).drop (index y))).length ≤ (w (p y)).length
    simp [bits]
  have step : Build (tickSize W.size) (localEnv W.env f v) (nextValue v) := by
    apply cur.tail.ext
    intro y; simp [nextValue,v,bits,← List.drop_one]
  have init : Build W.size W.env (fun x => v x 0) := by simpa [v,WB] using h.code
  apply (Build.iterate t.code init step).ext
  intro x; simp [v,unary]

theorem BB.lengthCode (code : WB W (fun x => bits (w x)))
    (small : Elementary W.size (fun x => (w x).length)) : BB W w := by
  let f := fun x => bits (w x)
  let v := fun (_ : W) i => unary i
  have cur : Build (tickSize W.size) (localEnv W.env f v) (fun y => v (now y) (index y)) := by
    apply Build.var (G := localEnv W.env f v) (some none)
    apply (small.compose (p := now (f := f)) (initial fun _ => Nat.le_refl _)).smaller
    intro y
    change (unary (index y)).length ≤ (w (now y)).length
    have e : index y < (f (now y)).length := y.property
    simpa [unary,f,bits] using Nat.le_of_lt e
  refine ⟨⟨small,?_⟩,code⟩
  have step : Build (tickSize W.size) (localEnv W.env f v) (nextValue v) := by
    apply (cur.push 0).ext
    intro y; simp [nextValue,v,unary,List.replicate_succ]
  apply (Build.iterate (v := v) code (Build.const (unary 0)) step).ext
  intro x; simp [v,bits]

end AckermannBVASS.ClockTM
