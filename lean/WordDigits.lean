import WordRows
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

def boolCode : Codec Bool where
  put b := [b]
  read w := match w with
    | [] => none
    | b::t => some (b,t)
  roundtrip := by intros; rfl

def BoolB : Rep Bool := fun W b => PB W (fun x => b x = true)

theorem bool_parser : Parses boolCode BoolB := by
  constructor
  · intro s b t e
    cases s <;> simp [boolCode] at e
    obtain ⟨rfl,rfl⟩ := e; simp
  intro W w u R k
  apply (((NB.const 0).lt u.len).guard (Q := fun x => ∃ b t, boolCode.read (w x) = some (b,t) ∧ R x b t) ?_).ext
  · intro x; cases w x <;> simp [boolCode]
  intro Y p l
  let b := fun y => (w (p y)).head?.getD false
  let t := fun y => (w (p y)).drop 1
  have e (y) : boolCode.read (w (p y)) = some (b y,t y) := by
    have m := l y; unfold b t
    cases g : w (p y) <;> simp [g,boolCode] at m ⊢
  apply (k p b t e ?_ ((u.pull p).drop (NB.const 1))).ext
  · intro y; rw [e y]; cases b y <;> simp
  apply ((u.pull p).head true).ext
  intro y; unfold b; cases (w (p y)).head? <;> simp

def number : Bits → Nat
  | [] => 0
  | b::t => 2*number t + if b then 1 else 0

theorem read_number (s : Bits) (fuel : Nat) (l : s.length ≤ fuel) :
    readNat s = (readRows boolCode fuel s).map (fun z => (number z.1,z.2)) := by
  induction fuel generalizing s with
  | zero =>
    have e : s = [] := by simpa using l
    simp [e,readNat,readRows]
  | succ k ih =>
    cases s with
    | nil => rfl
    | cons b w =>
      cases b with
      | false => rfl
      | true =>
        cases w with
        | nil => rfl
        | cons b t =>
          simp at l
          rw [readNat,ih t (by omega)]
          cases e : readRows boolCode k t <;> simp [readRows,boolCode] at e ⊢ <;> simp [e,number]

def bitAt (n i : Nat) := n / 2^i % 2 = 1

theorem num_bits (s : Bits) (n : Nat) :
    n = number s ↔ n / 2^s.length = 0 ∧
      ∀ i (l : i < s.length), (bitAt n i ↔ s[i] = true) := by
  induction s generalizing n with
  | nil => simp [number]
  | cons b s ih =>
    have aux (j : Nat) : n / 2^(j+1) = n/2 / 2^j := by
      rw [Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm]
    simp only [List.length_cons,aux,number]
    constructor
    · intro e
      have g := (ih (n/2)).mp (by split at e <;> omega)
      refine ⟨g.1,?_⟩
      intro i hi
      cases i with
      | zero => cases b <;> simp [bitAt] at e ⊢ <;> omega
      | succ i => simpa [bitAt,aux] using g.2 i (by omega)
    rintro ⟨m,u⟩
    have eq : n/2 = number s := by
      apply (ih _).mpr
      exact ⟨m,fun i l => by have t := u (i+1) (by omega); unfold bitAt at t; rw [aux] at t; exact t⟩
    have h := u 0 (by omega)
    cases b <;> simp [bitAt] at h ⊢ <;> omega

end AckermannBVASS.ClockTM
