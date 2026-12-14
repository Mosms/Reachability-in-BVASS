import BoundedOne.Complexity.ScalarSpace

/-! A binary, self-delimiting finite input for the scalar reachability
problem. A natural uses a continuation bit and a data bit per binary
digit, followed by 0. A list has a 1 before each element and a final 0.
Tuples concatenate fields. Negative integers encode their sign and
predecessor magnitude. -/
namespace BoundedOne.TuringInput
open Pebble

abbrev Bits := List Bool

structure Codec (α : Type) where
  put : α → Bits
  read : Bits → Option (α × Bits)
  roundtrip : ∀ a tail, read (put a ++ tail) = some (a, tail)

def natWord (n : Nat) : Bits :=
  if h : n = 0 then [false] else true :: (n%2 == 1) :: natWord (n/2)
termination_by n
decreasing_by omega

def readNat : Bits → Option (Nat × Bits)
  | false :: t => some (0,t)
  | true :: b :: t => do
    let (v,rest) ← readNat t
    return (2*v + (if b then 1 else 0),rest)
  | _ => none

theorem nat_roundtrip (n : Nat) (t : Bits) : readNat (natWord n ++ t) = some (n,t) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natWord]
    split
    · next hz => subst n; rfl
    · next hn =>
      simp only [List.cons_append,readNat,ih (n/2) (by omega)]
      by_cases he : n%2 = 1 <;> simp [he] <;> omega

theorem nat_fits (n : Nat) : n < 2^(natWord n).length := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natWord]
    split
    · next hz => subst n; decide
    · next hn =>
      have half := ih (n/2) (by omega)
      simp only [List.length_cons,Nat.pow_succ]
      omega

def natCode : Codec Nat := ⟨natWord,readNat,nat_roundtrip⟩

def pairCode (f : Codec α) (g : Codec β) : Codec (α × β) where
  put x := f.put x.1 ++ g.put x.2
  read w := do
    let (a,rest) ← f.read w
    let (b,tail) ← g.read rest
    return ((a,b),tail)
  roundtrip := by
    rintro ⟨a,b⟩ t
    simp [List.append_assoc,f.roundtrip,g.roundtrip]

def intCode : Codec Int where
  put z := match z with | .ofNat n => false :: natWord n | .negSucc n => true :: natWord n
  read w := match w with
    | [] => none
    | sign :: t => do
      let (n,tail) ← readNat t
      return ((if sign then Int.negSucc n else Int.ofNat n),tail)
  roundtrip := by intro z t; cases z <;> simp [nat_roundtrip]

def rows (f : Codec α) : List α → Bits
  | [] => [false]
  | x :: xs => true :: (f.put x ++ rows f xs)

def readRows (f : Codec α) : Nat → Bits → Option (List α × Bits)
  | _, false :: t => some ([],t)
  | k+1, true :: t => do
    let (x,more) ← f.read t
    let (xs,tail) ← readRows f k more
    return (x::xs,tail)
  | _, _ => none

theorem rows_count (f : Codec α) (xs : List α) : xs.length ≤ (rows f xs).length := by
  induction xs with
  | nil => simp [rows]
  | cons _ _ ih => simp [rows]; omega

private theorem rows_roundtrip (f : Codec α) (xs : List α) (t : Bits) (k : Nat)
    (fuel : xs.length ≤ k) : readRows f k (rows f xs ++ t) = some (xs,t) := by
  induction xs generalizing k with
  | nil => cases k <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => simp at fuel
    | succ k =>
      have hk : xs.length ≤ k := by simpa using fuel
      simp [rows,readRows,List.append_assoc,f.roundtrip,ih k hk]

def listCode (f : Codec α) : Codec (List α) where
  put := rows f
  read w := readRows f w.length w
  roundtrip := by
    intro a t
    apply rows_roundtrip
    have := rows_count f a
    simp; omega

abbrev Raw :=
  (List Nat) × (List (Nat × Nat)) × (List (Nat × Int × Nat)) ×
  (List (Nat × Nat × Int × Nat)) × (Nat × Nat)

def fields : Codec Raw :=
  let pair := pairCode natCode natCode
  let update := pairCode natCode (pairCode intCode natCode)
  pairCode (listCode natCode) (pairCode (listCode pair)
    (pairCode (listCode update) (pairCode (listCode (pairCode natCode update)) pair)))

def encode (g : Scalar) (t : Nat × Nat) : Bits := fields.put (g.caps,g.facts,g.unary,g.fork,t)

def parse (w : Bits) : Option (Scalar × (Nat × Nat)) := do
  let (⟨caps,facts,unary,fork,t⟩,tail) ← fields.read w
  if tail.isEmpty then return (⟨caps,facts,unary,fork⟩,t) else none

theorem parse_encode (g : Scalar) (t : Nat × Nat) : parse (encode g t) = some (g,t) := by
  have law := fields.roundtrip (g.caps,g.facts,g.unary,g.fork,t) []
  simp only [List.append_nil] at law
  cases g
  simp [parse,encode,law]

theorem encode_injective {g h : Scalar} {s t : Nat × Nat} (eq : encode g s = encode h t) :
    (g,s) = (h,t) := Option.some.inj ((parse_encode g s).symm.trans (eq ▸ parse_encode h t))

private theorem row_fits {n : Nat} {xs : List Nat} (hn : n ∈ xs) :
    (natWord n).length ≤ (rows natCode xs).length := by
  induction xs with
  | nil => simp at hn
  | cons a xs ih =>
    rcases List.mem_cons.mp hn with rfl | hs
    · change (natWord n).length ≤ (true :: (natWord n ++ rows natCode xs)).length
      simp; omega
    · have := ih hs
      change (natWord n).length ≤ (true :: (natWord a ++ rows natCode xs)).length
      simp; omega

private theorem fold_bound (xs : List Nat) (start cap : Nat)
    (init : start < cap) (each : ∀ x ∈ xs, x < cap) : xs.foldl max start < cap := by
  induction xs generalizing start with
  | nil => exact init
  | cons a xs ih =>
    exact ih _ (Nat.max_lt.mpr ⟨init,each a (by simp)⟩) (fun x member => each x (by simp [member]))

theorem input_fields (g : Scalar) (t : Nat × Nat) :
    g.caps.length ≤ (encode g t).length+1 ∧
    ScalarSpace.scalarBits g ≤ (encode g t).length+1 := by
  let n := (encode g t).length+1
  have hlen : (rows natCode g.caps).length ≤ (encode g t).length := by
    simp [encode,fields,pairCode,listCode]
  have hstates := rows_count natCode g.caps
  have hpow : 1 < 2^n := Nat.one_lt_pow (by omega : n ≠ 0) (by decide)
  have hb : g.bound < 2^n := fold_bound _ _ _ hpow (by
    intro x hx
    exact Nat.lt_of_lt_of_le (nat_fits x) (Nat.pow_le_pow_right (by decide) (by
      have := row_fits hx
      dsimp [n]; omega)))
  have hpos : g.bound ≠ 0 := by
    have step (xs : List Nat) (v : Nat) : v ≤ xs.foldl max v := by
      induction xs generalizing v with
      | nil => exact Nat.le_refl _
      | cons a xs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)
    have := step g.caps 1
    unfold Scalar.bound; omega
  have log := (Nat.log2_lt hpos).mpr hb
  dsimp [ScalarSpace.scalarBits,n] at *
  omega

end BoundedOne.TuringInput
