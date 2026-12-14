import Std

/-! Forward generation on K registers. The Boolean decision procedure uses
    an implicit graph of register words. Its path-length theorem and the
    soundness of all reachable words are proved below. The scalar bound used
    in 'decideScalar' is justified separately in the mathematical note. -/

namespace BoundedOne.Pebble

/-- The arguments to a rule are its premises, followed by its conclusion. -/
structure Rules where
  fact : Nat → Bool
  unary : Nat → Nat → Bool
  fork : Nat → Nat → Nat → Bool

inductive Derives (g : Rules) : Nat → Prop where
  | fact : g.fact x = true → Derives g x
  | unary : Derives g a → g.unary a x = true → Derives g x
  | fork : Derives g a → Derives g b → g.fork a b x = true → Derives g x

def enabled (g : Rules) (board : List Nat) (x : Nat) : Bool :=
  g.fact x || board.any (fun a => g.unary a x || board.any (fun b => g.fork a b x))

theorem enabled_sound {g : Rules} {board : List Nat} {x : Nat}
    (ok : ∀ a ∈ board, Derives g a) (h : enabled g board x = true) : Derives g x := by
  simp only [enabled, Bool.or_eq_true, List.any_eq_true] at h
  rcases h with hf | ⟨a, ha, hu | ⟨b, hb, hfork⟩⟩
  · exact .fact hf
  · exact .unary (ok a ha) hu
  · exact .fork (ok a ha) (ok b hb) hfork

/-- A word has exactly k digits, in base n+1. Digit 0 means empty,
    and digit x+1 holds configuration x. -/
def slots (base : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, code => code % base :: slots base k (code / base)

def readDigit : Nat → Option Nat
  | 0 => none
  | d+1 => some d

def live (digits : List Nat) := digits.filterMap readDigit

/-- Check one insertion or deletion at a single register. -/
def change (g : Rules) (old : List Nat) : List Nat → List Nat → Bool
  | a :: as, b :: bs =>
    if a = b then change g old as bs
    else as == bs && (b == 0 || (a == 0 && enabled g old (b-1)))
  | _, _ => false

def Good (g : Rules) (ds : List Nat) := ∀ d ∈ ds, d ≠ 0 → Derives g (d-1)

theorem live_good {g : Rules} {ds : List Nat} (h : Good g ds) :
    ∀ x ∈ live ds, Derives g x := by
  intro x hx
  obtain ⟨d, hd, he⟩ := List.mem_filterMap.mp hx
  cases d with
  | zero => simp [readDigit] at he
  | succ d =>
    have eq : d = x := by simpa [readDigit] using he
    subst x
    exact h (d+1) hd (by omega)

theorem change_sound {g : Rules} {old : List Nat} (ho : ∀ x ∈ old, Derives g x)
    (a b : List Nat) (ha : Good g a) (step : change g old a b = true) : Good g b := by
  induction a generalizing b with
  | nil => cases b <;> simp [change] at step
  | cons x xs ih =>
    cases b with
    | nil => simp [change] at step
    | cons y ys =>
      have tail : Good g xs := fun d hd hn => ha d (by simp [hd]) hn
      by_cases eq : x = y
      · subst y
        simp [change] at step
        intro d hd hn
        rcases List.mem_cons.mp hd with rfl | hd
        · exact ha _ (by simp) hn
        · exact ih ys tail step d hd hn
      · simp only [change, ite_eq_right eq, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at step
        obtain ⟨rfl, hs⟩ := step
        intro d hd hn
        rcases List.mem_cons.mp hd with rfl | hd
        · rcases hs with hz | ⟨_, h⟩
          · contradiction
          · exact enabled_sound ho h
        · exact tail d hd hn

/-- Enumerate midpoint codes using a counter. No list of vertices is built. -/
def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => if p n then true else anyBelow p n

theorem anyBelow_spec (p : Nat → Bool) (n : Nat) :
    anyBelow p n = true ↔ ∃ i < n, p i = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    by_cases h : p n = true
    · simp only [anyBelow, h, ↓reduceIte, true_iff]
      exact ⟨n, by omega, h⟩
    · rw [anyBelow, ite_eq_right h, ih]
      constructor
      · rintro ⟨i, hi, hp⟩
        exact ⟨i, by omega, hp⟩
      · rintro ⟨i, hi, hp⟩
        have : i ≠ n := fun e => h (e ▸ hp)
        exact ⟨i, by omega, hp⟩

inductive Walk {V : Type} (e : V → V → Bool) : Nat → V → V → Prop where
  | nil : Walk e 0 v v
  | cons : e u v = true → Walk e n v w → Walk e (n+1) u w

theorem Walk.join {V} {e : V → V → Bool} {u v w} {a b}
    (s : Walk e a u v) (t : Walk e b v w) : Walk e (a+b) u w := by
  induction s with
  | nil => simpa using t
  | cons h _ ih => simpa [Nat.succ_add] using Walk.cons h (ih t)

theorem Walk.split {V} {e : V → V → Bool} {u w} {n}
    (s : Walk e n u w) (a : Nat) (ha : a ≤ n) :
    ∃ v, Walk e a u v ∧ Walk e (n-a) v w := by
  induction s generalizing a with
  | nil =>
    have : a = 0 := by omega
    subst a
    exact ⟨_, .nil, .nil⟩
  | cons h tail ih =>
    cases a with
    | zero => exact ⟨_, .nil, .cons h tail⟩
    | succ a =>
      obtain ⟨v, left, right⟩ := ih a (by omega)
      exact ⟨v, .cons h left, by simpa using right⟩

def midpoint {N : Nat} (edge : Fin N → Fin N → Bool) : Nat → Fin N → Fin N → Bool
  | 0, a, b => a == b || edge a b
  | d+1, a, b => anyBelow (fun i => if h : i < N then
      midpoint edge d a ⟨i,h⟩ && midpoint edge d ⟨i,h⟩ b else false) N

theorem midpoint_spec {N : Nat} (e : Fin N → Fin N → Bool) (d : Nat) (a b : Fin N) :
    midpoint e d a b = true ↔ ∃ n ≤ 2^d, Walk e n a b := by
  induction d generalizing a b with
  | zero =>
    simp only [midpoint, Bool.or_eq_true, beq_iff_eq, Nat.pow_zero]
    constructor
    · rintro (rfl | h)
      · exact ⟨0, by omega, .nil⟩
      · exact ⟨1, by omega, .cons h .nil⟩
    · rintro ⟨n, hn, w⟩
      cases w with
      | nil => exact Or.inl rfl
      | cons h t =>
        have he : _ = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ hn)
        cases he
        cases t
        exact Or.inr h
  | succ d ih =>
    rw [midpoint, anyBelow_spec]
    constructor
    · rintro ⟨i, hi, h⟩
      simp only [dite_eq_left hi, Bool.and_eq_true, ih] at h
      obtain ⟨⟨n, hn, first⟩, m, hm, last⟩ := h
      exact ⟨n+m, by rw [Nat.pow_succ]; omega, first.join last⟩
    · rintro ⟨n, hn, w⟩
      let m := min n (2^d)
      obtain ⟨i, first, last⟩ := w.split m (Nat.min_le_left ..)
      refine ⟨i.val, i.isLt, ?_⟩
      simp only [dite_eq_left i.isLt, Bool.and_eq_true, ih]
      exact ⟨⟨m, Nat.min_le_right .., first⟩, n-m, by dsimp [m]; rw [Nat.pow_succ] at hn; omega, last⟩

/-- A walk with no repeated source vertex. Its final vertex may also occur
    as a source, which still gives the required length bound. -/
private inductive Simple {V : Type} (e : V → V → Bool) : V → List V → V → Prop where
  | nil : Simple e v [] v
  | cons : a ∉ ds → e a b = true → Simple e b ds z → Simple e a (a :: ds) z

private theorem Simple.fromMember {V} {e : V → V → Bool} {v ds z a}
    (h : Simple e v ds z) (mem : a ∈ ds) : ∃ tail, Simple e a tail z := by
  induction h with
  | nil => simp at mem
  | cons fresh edge rest ih =>
    rcases List.mem_cons.mp mem with rfl | hm
    · exact ⟨_, .cons fresh edge rest⟩
    · exact ih hm

private theorem discardCycles {V} {e : V → V → Bool} {n a b}
    (w : Walk e n a b) : ∃ ds, Simple e a ds b := by
  induction w with
  | nil => exact ⟨[], .nil⟩
  | @cons u _ _ _ he _ ih =>
    obtain ⟨ds,h⟩ := ih
    by_cases mem : u ∈ ds
    · exact h.fromMember mem
    · exact ⟨_, .cons mem he h⟩

private theorem Simple.asWalk {V} {e : V → V → Bool} {v ds z}
    (h : Simple e v ds z) : Walk e ds.length v z := by
  induction h with
  | nil => exact .nil
  | cons _ edge _ ih => exact .cons edge ih

private theorem Simple.lengthBound {N} {e : Fin N → Fin N → Bool} {v ds z}
    (h : Simple e v ds z) (allowed : List Nat)
    (subset : ∀ i ∈ ds, i.val ∈ allowed) : ds.length ≤ allowed.length := by
  induction h generalizing allowed with
  | nil => simp
  | @cons ds a _ _ fresh _ _ ih =>
    have keep : a.val ∈ allowed := subset a (by simp)
    have small := ih (allowed.erase a.val) (by
      intro i hi
      have ne : i.val ≠ a.val := fun eq => fresh (Fin.ext eq ▸ hi)
      exact (List.mem_erase_of_ne ne).mpr (subset i (List.mem_cons_of_mem _ hi)))
    have nonempty : allowed ≠ [] := by intro he; simp [he] at keep
    have pos : 0 < allowed.length := List.length_pos_iff.mpr nonempty
    rw [List.length_erase_of_mem keep] at small
    simp only [List.length_cons]
    omega

theorem midpoint_reaches {N d} (e : Fin N → Fin N → Bool) (a b : Fin N)
    (depth : N ≤ 2^d) : midpoint e d a b = true ↔ ∃ n, Walk e n a b := by
  rw [midpoint_spec]
  constructor
  · rintro ⟨n, _, w⟩
    exact ⟨n,w⟩
  · rintro ⟨_, w⟩
    obtain ⟨ds, simple⟩ := discardCycles w
    have bound := simple.lengthBound (List.range N)
      (fun i _ => List.mem_range.mpr i.isLt)
    rw [List.length_range] at bound
    exact ⟨_, Nat.le_trans bound depth, simple.asWalk⟩

structure Scalar where
  caps : List Nat
  facts : List (Nat × Nat)
  unary : List (Nat × Int × Nat)       -- source, offset, destination
  fork : List (Nat × Nat × Int × Nat)  -- left, right, offset, destination

def Scalar.bound (g : Scalar) := g.caps.foldl max 1
def Scalar.count (g : Scalar) := g.caps.length * (g.bound+1)
def Scalar.decode (g : Scalar) (id : Nat) := (id / (g.bound+1), id % (g.bound+1))
def Scalar.valid (g : Scalar) (p : Nat × Nat) :=
  (g.caps[p.1]?).any (fun cap => p.2 ≤ cap)

def Scalar.rulesWith (g : Scalar) (decode : Nat → Nat × Nat) : Rules where
  fact z := let t := decode z
            g.valid t && g.facts.contains t
  unary a z := let s := decode a
               let t := decode z
               g.valid t && g.unary.any (fun (p,c,q) =>
                 p == s.1 && q == t.1 && (s.2 : Int) + c == (t.2 : Int))
  fork a b z := let s := decode a
                let u := decode b
                let t := decode z
                g.valid t && g.fork.any (fun (p,r,c,q) =>
                  p == s.1 && r == u.1 && q == t.1 &&
                  (s.2 : Int) + (u.2 : Int) + c == (t.2 : Int))

def Scalar.rules (g : Scalar) : Rules := g.rulesWith g.decode

/-- The finite-tree semantics on the original (state, counter) pairs. -/
inductive ScalarProof (g : Scalar) : Nat × Nat → Prop where
  | fact : v ∈ g.facts → g.valid v = true → ScalarProof g v
  | unary : ScalarProof g a → (a.1, c, t.1) ∈ g.unary →
      (a.2 : Int) + c = (t.2 : Int) → g.valid t = true → ScalarProof g t
  | fork : ScalarProof g a → ScalarProof g b → (a.1, b.1, c, t.1) ∈ g.fork →
      (a.2 : Int) + (b.2 : Int) + c = (t.2 : Int) → g.valid t = true → ScalarProof g t

theorem decodeWith_derivation {decode : Nat → Nat × Nat} {g : Scalar} {n : Nat} (h : Derives (g.rulesWith decode) n) :
    ScalarProof g (decode n) := by
  induction h with
  | fact h =>
    simp only [Scalar.rulesWith, Bool.and_eq_true] at h
    exact .fact (by simpa using h.2) h.1
  | unary _ h ih =>
    simp only [Scalar.rulesWith, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hv, ⟨p,c,q⟩, member, hm⟩ := h
    simp only [beq_iff_eq] at hm
    obtain ⟨⟨rfl,rfl⟩, he⟩ := hm
    exact .unary ih member he hv
  | fork _ _ h ih₁ ih₂ =>
    simp only [Scalar.rulesWith, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨hv, ⟨p,r,c,q⟩, member, hm⟩ := h
    simp only [beq_iff_eq] at hm
    obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,he⟩ := hm
    exact .fork ih₁ ih₂ member he hv

private theorem foldMax_base (xs : List Nat) (a : Nat) : a ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih (max a x))

private theorem foldMax_mem {x : Nat} (xs : List Nat) (a : Nat) (h : x ∈ xs) :
    x ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · exact Nat.le_trans (Nat.le_max_right ..) (foldMax_base ys (max a x))
    · exact ih (max a y) mem

private theorem decode_target {g : Scalar} {v : Nat × Nat} (legal : g.valid v = true) :
    g.decode (v.1 * (g.bound+1) + v.2) = v := by
  simp only [Scalar.valid] at legal
  cases h : g.caps[v.1]? with
  | none => simp [h, Option.any] at legal
  | some cap =>
    have hv : v.2 ≤ cap := by simpa [h, Option.any] using legal
    have hb : cap ≤ g.bound := foldMax_mem g.caps 1 (List.mem_iff_getElem?.mpr ⟨_, h⟩)
    have small : v.2 < g.bound+1 := by omega
    have pos : 0 < g.bound+1 := by omega
    simp [Scalar.decode, Nat.add_comm (v.1 * _), Nat.add_mul_div_right _ _ pos,
      Nat.div_eq_of_lt small, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt small]

def boardCount (n k : Nat) := (n+1)^k

/-- The last vertex is a sink reached when any register holds the target. -/
def boardEdge (g : Rules) (n k target : Nat)
    (a b : Fin (boardCount n k + 1)) : Bool :=
  let ds := slots (n+1) k a.val
  if a.val = boardCount n k then false
  else if b.val = boardCount n k then (live ds).contains target
  else change g (live ds) ds (slots (n+1) k b.val)

private def invariant (g : Rules) (n k t : Nat) (v : Fin (boardCount n k + 1)) :=
  if v.val = boardCount n k then Derives g t else Good g (slots (n+1) k v.val)

private theorem invariant_step {g : Rules} {n k t} {a b : Fin (boardCount n k + 1)}
    (ha : invariant g n k t a) (h : boardEdge g n k t a b = true) :
    invariant g n k t b := by
  by_cases src : a.val = boardCount n k
  · simp [boardEdge, src] at h
  · simp [invariant, src] at ha
    by_cases dst : b.val = boardCount n k
    · simp [boardEdge, src, dst] at h
      simp only [invariant, ite_eq_left dst]
      exact live_good ha t (by simpa using h)
    · simp [boardEdge, src, dst] at h
      exact (ite_eq_right dst : invariant g n k t b = _).mpr
        (change_sound (live_good ha) _ _ ha h)

private theorem zero_slots (g : Rules) (n k : Nat) : Good g (slots (n+1) k 0) := by
  induction k with
  | zero => simp [Good, slots]
  | succ k ih =>
    simp only [slots, Nat.zero_mod, Nat.zero_div, Good, List.mem_cons] at *
    rintro d (rfl | hd) hn
    · contradiction
    · exact ih d hd hn

theorem Walk.preserves {V} {e : V → V → Bool} {n a b} (w : Walk e n a b)
    (P : V → Prop) (step : ∀ {u v}, P u → e u v = true → P v) (ha : P a) : P b := by
  induction w with
  | nil => exact ha
  | cons h _ ih => exact ih (step ha h)

theorem walk_to_sink {g : Rules} {n k target m : Nat}
    (w : Walk (boardEdge g n k target) m ⟨0,by omega⟩ ⟨boardCount n k,by omega⟩) :
    Derives g target := by
  have pos : 0 < boardCount n k := Nat.pow_pos (by omega : 0<n+1)
  have start : invariant g n k target ⟨0,by omega⟩ := by
    simp [invariant,show 0 ≠ boardCount n k by omega,zero_slots]
  simpa [invariant] using w.preserves _ (fun hs he => invariant_step hs he) start

def decideWith (g : Scalar) (k : Nat) (target : Nat × Nat) :=
  let n := g.count
  let boards := boardCount n k
  let t := target.1 * (g.bound+1) + target.2
  g.valid target && midpoint (boardEdge g.rules n k t) (boards.log2+1)
    ⟨0, by omega⟩ ⟨boards, by omega⟩

theorem decideWith_sound {g : Scalar} {k : Nat} {target : Nat × Nat}
    (accept : decideWith g k target = true) :
    Derives g.rules (target.1 * (g.bound+1) + target.2) := by
  let n := g.count
  let t := target.1 * (g.bound+1) + target.2
  let boards := boardCount n k
  have pos : 0 < boards := Nat.pow_pos (by omega : 0 < n+1)
  simp only [decideWith, Bool.and_eq_true] at accept
  obtain ⟨_, search⟩ := accept
  obtain ⟨_, _, w⟩ := (midpoint_spec _ _ _ _).mp search
  have start : invariant g.rules n k t ⟨0, by omega⟩ := by
    simp [invariant, show 0 ≠ boardCount n k by omega, zero_slots]
  have result := w.preserves (invariant g.rules n k t) (fun hs he => invariant_step hs he) start
  simpa [invariant, boards, n] using result

/-- For every register budget, the executable accepts exactly when a finite
    path to acceptance exists in the corresponding register graph. -/
theorem decideWith_iff {g : Scalar} {k : Nat} {target : Nat × Nat} :
    let n := g.count
    let boards := boardCount n k
    let t := target.1 * (g.bound+1) + target.2
    decideWith g k target = true ↔ g.valid target = true ∧
      ∃ m, Walk (boardEdge g.rules n k t) m ⟨0,by omega⟩ ⟨boards,by omega⟩ := by
  dsimp only
  simp only [decideWith, Bool.and_eq_true]
  have pos : 0 < boardCount g.count k := Nat.pow_pos (by omega : 0 < g.count + 1)
  rw [midpoint_reaches]
  exact (Nat.log2_lt (show boardCount g.count k ≠ 0 by omega)).mp (by omega)

def registerBudget (states bits : Nat) := 16 * (states+bits+1)^2

def decideScalar (g : Scalar) (target : Nat × Nat) :=
  decideWith g (min g.count (registerBudget g.caps.length (g.bound.log2+1))) target

theorem decideScalar_sound {g : Scalar} {target : Nat × Nat}
    (accept : decideScalar g target = true) : ScalarProof g target := by
  have legal : g.valid target = true := (decideWith_iff.mp accept).1
  have tree := decodeWith_derivation (decode := g.decode) (decideWith_sound accept)
  rwa [decode_target legal] at tree

private def exampleGrammar : Scalar :=
  ⟨[1], [(0,0)], [(0,1,0)], []⟩

-- The actual sparse register graph: one register can hold a fact, but a
-- unary placement needs its still-live premise and an empty register.
#guard decideWith exampleGrammar 1 (0,0)
#guard !decideWith exampleGrammar 1 (0,1)
#guard decideWith exampleGrammar 2 (0,1)
#guard !decideWith exampleGrammar 2 (0,2)
#guard decideScalar exampleGrammar (0,1)

-- The only binary proof of zero needs its one-valued premise twice.
private def repeatedPremise : Scalar :=
  ⟨[1], [(0,1)], [], [(0,0,-2,0)]⟩
#guard decideScalar repeatedPremise (0,0)
#guard !decideWith repeatedPremise 1 (0,0)

-- Two occurrences of state 0 are free to choose different values.
private def independentPremises : Scalar :=
  ⟨[2,2], [(0,0),(0,2)], [], [(0,0,-1,1)]⟩
#guard enabled independentPremises.rules [0,2] 4
#guard !enabled independentPremises.rules [0] 4
#guard !enabled independentPremises.rules [2] 4

-- A legal target may require an intermediate value outside its state's cap.
private def overshoot : Scalar := ⟨[1], [(0,0)], [(0,2,0),(0,-1,0)], []⟩
#guard !decideScalar overshoot (0,1)

end BoundedOne.Pebble
