import Std

namespace Planar.Time.RoutineNetwork

universe uI uU uQ uM

inductive Action (U : Type uU) (Q : Type uQ) where
  | halt (bit : Bool)
  | move (update : U) (nextPC : Q)

structure Routine (I : Type uI) (U : Type uU) (Q : Type uQ) where
  entry : Q
  step : Q → I → Action U Q

variable {I : Type uI} {U : Type uU} {Q : Type uQ} {M : Type uM}

-- Time counts transitions: observing a halt costs zero, and changing blocks costs one silent transition.
inductive Runs (p : Routine I U Q) (read : M → I) (exec : U → M → M) :
    Q → M → Nat → Bool → M → Prop where
  | ret {q x b}
      (hs : p.step q (read x) = .halt b) :
      Runs p read exec q x 0 b x
  | tick {q x u q' n b y}
      (hs : p.step q (read x) = .move u q')
      (tail : Runs p read exec q' (exec u x) n b y) :
      Runs p read exec q x (n + 1) b y

inductive Route (B : Type) where
  | finish (answer : Bool)
  | enter (dst : B)

structure Network (I : Type uI) (U : Type uU) (k : Nat) where
  size : Fin k → Nat
  block : (j : Fin k) → Routine I U (Fin (size j))
  route : Fin k → Bool → Route (Fin k)

variable {k : Nat}

abbrev LinkedPC (N : Network I U k) :=
  Sigma (fun j : Fin k => Fin (N.size j))

def silentExec (exec : U → M → M) : Option U → M → M
  | none, x => x
  | some u, x => exec u x

def linked (N : Network I U k) (s : Fin k) : Routine I (Option U) (LinkedPC N) where
  entry := ⟨s, (N.block s).entry⟩
  step pc i :=
    match pc with
    | ⟨j, q⟩ =>
      match (N.block j).step q i with
      | .move u r => .move (some u) ⟨j, r⟩
      | .halt b =>
        match N.route j b with
        | .finish a => .halt a
        | .enter d => .move none ⟨d, (N.block d).entry⟩

inductive Complete (N : Network I U k) (read : M → I) (exec : U → M → M) :
    Fin k → M → List Nat → Nat → Bool → M → Prop where
  | last {j x n b y a}
      (body : Runs (N.block j) read exec (N.block j).entry x n b y)
      (hr : N.route j b = .finish a) :
      Complete N read exec j x [n] 0 a y
  | hop {j x n b y d ns hops a out}
      (body : Runs (N.block j) read exec (N.block j).entry x n b y)
      (hr : N.route j b = .enter d)
      (rest : Complete N read exec d y ns hops a out) :
      Complete N read exec j x (n :: ns) (hops + 1) a out

private theorem liftBlock (N : Network I U k) (read : M → I) (exec : U → M → M)
    (s j : Fin k) {q : Fin (N.size j)} {x y : M} {n : Nat} {b : Bool}
    (h : Runs (N.block j) read exec q x n b y)
    {extra : Nat} {answer : Bool} {out : M} :
    (∀ r : Fin (N.size j), (N.block j).step r (read y) = .halt b →
      Runs (linked N s) read (silentExec exec) ⟨j, r⟩ y extra answer out) →
    Runs (linked N s) read (silentExec exec) ⟨j, q⟩ x (n + extra) answer out := by
  induction h with
  | ret hs =>
    intro haltAt
    simpa only [Nat.zero_add] using haltAt _ hs
  | @tick q x u q' n b y hs tail ih =>
    intro haltAt
    have stepEq : (linked N s).step ⟨j, q⟩ (read x) = .move (some u) ⟨j, q'⟩ := by
      simp [linked, hs]
    rw [Nat.add_right_comm n 1 extra]
    exact Runs.tick stepEq (ih haltAt)

private theorem linkedRunAt (N : Network I U k) (read : M → I) (exec : U → M → M)
    (s : Fin k) {j x ns hops a out}
    (h : Complete N read exec j x ns hops a out) :
    Runs (linked N s) read (silentExec exec) ⟨j, (N.block j).entry⟩
      x (ns.sum + hops) a out := by
  induction h with
  | @last j x n b y a body hr =>
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    apply liftBlock N read exec s j body (extra := 0)
    intro r hs
    apply Runs.ret
    simp [linked, hs, hr]
  | @hop j x n b y d ns hops a out body hr rest ih =>
    have cost : (n :: ns).sum + (hops + 1) = n + ((ns.sum + hops) + 1) := by
      simp only [List.sum_cons, Nat.add_assoc]
    rw [cost]
    apply liftBlock N read exec s j body (extra := (ns.sum + hops) + 1)
    intro r hs
    have stepEq : (linked N s).step ⟨j, r⟩ (read y) =
        .move none ⟨d, (N.block d).entry⟩ := by
      simp [linked, hs, hr]
    exact Runs.tick stepEq ih

theorem linked_complete (N : Network I U k) (read : M → I) (exec : U → M → M)
    {s x localTimes nonterminalReturns answer out}
    (h : Complete N read exec s x localTimes nonterminalReturns answer out) :
    Runs (linked N s) read (silentExec exec) (linked N s).entry
      x (localTimes.sum + nonterminalReturns) answer out :=
  linkedRunAt N read exec s h

end Planar.Time.RoutineNetwork
