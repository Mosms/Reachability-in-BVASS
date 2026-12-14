import Copies

namespace AckermannBVASS.Scheme
open Invariant
abbrev Terms (d n : Nat) := Fin d → AffineTerm n

def eval (A : Terms d n) (u : Vec n) : Effect d := fun j => (A j).value u

def nonnegative (A : Terms d n) : Presburger n :=
  Presburger.all ((List.finRange d).map fun j =>
    let t := (A j).scale (-1)
    .le t.coefficients t.constant)

theorem nonnegative_spec (A : Terms d n) (u : Vec n) :
    (nonnegative A).holds u ↔ ∀ j, 0 ≤ eval A u j := by
  simp only [nonnegative,Presburger.all_correct,List.forall_mem_map,List.mem_finRange,
    forall_const,Presburger.holds,eval]
  apply forall_congr'
  intro j
  change ((A j).scale (-1)).value u ≤ 0 ↔ _
  rw [AffineTerm.value_scale]
  omega

def shift (A : Terms d n) (a : Effect d) : Terms d n :=
  fun j => (A j).add (AffineTerm.const n (a j))

theorem eval_shift (A : Terms d n) (a : Effect d) (u : Vec n) :
    eval (shift A a) u = addEffect (eval A u) a := by
  funext j; simp [eval,shift,addEffect]

def guard (A : Terms d n) : Word d → Presburger n
  | [] => nonnegative A
  | a::w => .and (nonnegative A) (guard (shift A a) w)

theorem guard_spec (A : Terms d n) (w : Word d) (u : Vec n) :
    (guard A w).holds u ↔ prefixSafe (eval A u) w := by
  induction w generalizing A with
  | nil => simp [guard,nonnegative_spec,prefixSafe,wordEffect]
  | cons a w ih =>
    rw [guard,Presburger.holds,nonnegative_spec,ih,eval_shift]
    constructor
    · rintro ⟨h,t⟩
      exact (Trace.cons h (Trace.of_prefixSafe t)).prefixSafe
    · intro h
      cases Trace.of_prefixSafe h with
      | cons h t => exact ⟨h,t.prefixSafe⟩

def lift (A : Terms d n) : Terms d (n+1) := fun j => push 1 (A j)
def lastStart (A : Terms d n) (w : Word d) : Terms d (n+1) :=
  fun j => (lift A j).add ((coord (leftVars n (0 : Fin 1))).scale (wordEffect w j))

theorem eval_lift (A : Terms d n) (u : Vec n) (k : Vec 1) :
    eval (lift A) (prependValues n k u) = eval A u := by
  funext j; simp [lift,eval]

theorem last_spec (A : Terms d n) (u : Vec n) (k : Vec 1) (w : Word d) :
    eval (lastStart A w) (prependValues n k u) = advance (eval A u) w (k 0) := by
  funext j
  simp [eval,lastStart,lift,prependValues_left,advance]

structure Block (d : Nat) where
  word : Word d
  loop : Bool

inductive Realizes : List (Block d) → Effect d → Effect d → Prop where
  | nil : Realizes [] x x
  | cons : (b.loop = true ∨ k = 0) → Trace x (copies b.word (k+1)) y →
      Realizes bs y z → Realizes (b::bs) x z

def count (n : Nat) (loop : Bool) : Presburger (n+1) :=
  if loop then Presburger.all [] else zeros (fun j : Fin 1 => coord (leftVars n j))

theorem count_spec (n : Nat) (loop : Bool) (u : Vec n) (k : Vec 1) :
    (count n loop).holds (prependValues n k u) ↔ loop = true ∨ k 0 = 0 := by
  cases loop
  · simp [count,zeros_iff,prependValues_left,Fin.forall_fin_one]
  · simp [count,Presburger.all_correct]

def encode : List (Block d) → {n : Nat} → Terms d n → Terms d n → Presburger n
  | [],_,A,B => zeros (fun j => (A j).add ((B j).scale (-1)))
  | b::bs,n,A,B => Presburger.bind n 1
      (.and (count n b.loop) (.and (guard (lift A) b.word)
        (.and (guard (lastStart A b.word) b.word)
          (encode bs (shift (lastStart A b.word) (wordEffect b.word)) (lift B)))))

theorem encode_spec (bs : List (Block d)) (A B : Terms d n) (u : Vec n) :
    (encode bs A B).holds u ↔ Realizes bs (eval A u) (eval B u) := by
  induction bs generalizing n with
  | nil =>
    rw [encode,zeros_iff]
    simp only [AffineTerm.value_add,AffineTerm.value_scale]
    constructor
    · intro h
      have eq : eval A u = eval B u := funext fun j => by have := h j; unfold eval; omega
      rw [eq]
      exact .nil
    · intro t
      have eq : eval A u = eval B u := by
        generalize eval A u = x, eval B u = y at *
        cases t; rfl
      intro j
      have := congrFun eq j
      unfold eval at this
      omega
  | cons b bs ih =>
    rw [encode,Presburger.bind_correct]
    simp only [Presburger.holds,count_spec,guard_spec,eval_lift,last_spec,ih,eval_shift,← advance_next]
    constructor
    · rintro ⟨k,ok,a,c,t⟩
      exact .cons ok (repeated.mpr ⟨a,c,rfl⟩) t
    · intro t
      cases t with
      | cons ok h rest =>
        rename_i k y
        obtain ⟨a,c,rfl⟩ := repeated.mp h
        exact ⟨fun _ => k,ok,a,c,rest⟩

end AckermannBVASS.Scheme
