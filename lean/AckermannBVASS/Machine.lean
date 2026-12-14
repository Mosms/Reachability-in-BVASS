import AckermannBVASS.Hierarchy
import AckermannBVASS.Encoding

namespace AckermannBVASS

open BoundedOne.Turing

/-- Primitive-recursive functions on tuples, represented by their formation rules. -/
inductive Primitive : (n : Nat) → ( (Fin n → Nat) → Nat) → Prop
  | zero (n : Nat) : Primitive n (fun _ => 0)
  | succ : Primitive 1 (fun x => x 0 + 1)
  | proj (j : Fin n) : Primitive n (fun x => x j)
  | comp {g : Fin m → (Fin n → Nat) → Nat}
      (outer : Primitive m f) (inner : ∀ j : Fin m, Primitive n (g j)) :
      Primitive n (fun x => f (fun j => g j x))
  | recursion (base : Primitive n f) (step : Primitive (n+2) g) :
      Primitive (n+1) (fun x => Nat.rec (f (fun j => x j.succ))
        (fun t v => g (Fin.cases t (Fin.cases v (fun j => x j.succ)))) (x 0))

def PrimitiveUnary (f : Nat → Nat) : Prop := Primitive 1 (fun x => f (x 0))

theorem iterate_primitive {f : Nat → Nat} (hf : PrimitiveUnary f) :
    Primitive 2 (fun x => iterate f (x 0) (x 1)) := by
  have step : Primitive 3 (fun x => f (x 1)) :=
    Primitive.comp hf (fun _ => Primitive.proj 1)
  suffices h : Primitive 2 (fun x =>
    Nat.rec (x 1) (fun _ v => f v) (x 0)) by
    have eq (n s : Nat) : Nat.rec s (fun _ v => f v) n = iterate f n s := by
      induction n with
      | zero => rfl
      | succ n ih => rw [iterate_succ_right]; exact congrArg f ih
    have same : (fun x : Fin 2 → Nat => Nat.rec (x 1) (fun _ v => f v) (x 0)) =
        (fun x : Fin 2 → Nat => iterate f (x 0) (x 1)) :=
      funext fun x => eq (x 0) (x 1)
    rwa [same] at h
  have base : Primitive 1 (fun x => x 0) := Primitive.proj 0
  have recursor := Primitive.recursion base step
  exact recursor

theorem F_primitive (i : Nat) : PrimitiveUnary (F i) := by
  induction i with
  | zero => exact Primitive.succ
  | succ i ih =>
    have inner : ∀ j : Fin 2, Primitive 1 (fun x =>
        (Fin.cases (x 0+1) (fun _ => x 0) j)) := by
      intro j
      exact Fin.cases Primitive.succ (fun _ => Primitive.proj 0) j
    exact Primitive.comp (iterate_primitive ih) inner

def TimeBound (L : Language) (b : Nat → Nat) : Prop :=
  ∃ M : Machine, ∀ w, ∃ n a, n ≤ b w.length ∧
    result M w n = some a ∧ (a = true ↔ L w)

def AckermannTime (L : Language) : Prop :=
  ∃ p, PrimitiveUnary p ∧ TimeBound L (fun n => Fomega (p n))

def PrimitiveRecursiveTime (L : Language) : Prop :=
  ∃ p, PrimitiveUnary p ∧ TimeBound L p

theorem timeBound_mono {L : Language} {b c : Nat → Nat} (h : TimeBound L b)
    (le : ∀ n, b n ≤ c n) : TimeBound L c := by
  obtain ⟨M, hM⟩ := h
  refine ⟨M, fun w => ?_⟩
  obtain ⟨n,a,hn,ha,ok⟩ := hM w
  exact ⟨n,a,Nat.le_trans hn (le _),ha,ok⟩

/-- The final passage from a dimension-dependent finite level to the diagonal bound. -/
theorem ackermann_of_finite_level {L : Language} (level input preprocessing : Nat → Nat)
    (hp : PrimitiveUnary preprocessing)
    (hl : ∀ n, level n ≤ preprocessing n+1) (hi : ∀ n, input n ≤ preprocessing n)
    (h : TimeBound L (fun n => F (level n) (input n))) : AckermannTime L :=
  ⟨preprocessing,hp,timeBound_mono h (fun n => F_diagonal (hl n) (hi n))⟩

theorem primitive_time_of_finite_level {L : Language} (i : Nat) {resource : Nat → Nat}
    (hp : PrimitiveUnary resource) (h : TimeBound L (fun n => F i (resource n))) :
    PrimitiveRecursiveTime L :=
  ⟨(fun n => F i (resource n)),Primitive.comp (F_primitive i) (fun _ => hp),h⟩

end AckermannBVASS
