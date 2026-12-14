import Indexing
import Decider

namespace AckermannBVASS.Pipeline
open Rank Trees Arity Encoding

structure Split (T : Rows.Table D d q) where
  free : Sets D d q
  extra : List (Ranked (grammar (Rows.system T) (fun u => (free u).atVec)))
  sound : ∀ p x, (free p).atVec x → Reach (Rows.system T) p x
  cover : outside (Rows.system T) free extra

structure Algorithms (d : Nat) where
  solve : Unary.Solver d d
  split : ∀ {q} (T : Rows.Table d d q), Binary (Rows.system T) → Split T

variable (alg : Algorithms d)

def decideSystem (S : PlainSystem Nat d) (p : Nat) (x : Vec d) : Bool :=
  let T := prepare d S p
  let data := alg.split T (prepare_binary d S p)
  Rows.decideRoot alg.solve (Nat.le_refl d) T data.free data.extra
    (number (support (splitRules S) (.inl p)) (.inl p)) x

theorem decideSystem_spec (S : PlainSystem Nat d) (p : Nat) (x : Vec d) :
    decideSystem alg S p x = true ↔ Reach S.labelled p x := by
  let data := alg.split (prepare d S p) (prepare_binary d S p)
  exact (Rows.decideRoot_spec alg.solve (Nat.le_refl d) _ _ _ (prepare_binary d S p)
    data.sound data.cover _ x).trans (prepare_iff d S p x)

def dispatch (e : Nat) (S : PlainSystem Nat e) (p : Nat) (x : Vec e) :=
  if h : e = d then decideSystem alg (h ▸ S) p (h ▸ x) else false

theorem dispatch_spec (e : Nat) (S : PlainSystem Nat e) (p : Nat) (x : Vec e) :
    dispatch alg e S p x = true ↔ e = d ∧ Reach S.labelled p x := by
  by_cases h : e = d
  · subst e
    simp [dispatch,decideSystem_spec]
  · simp [dispatch,h]

def runRaw (r : RawInstance) : Bool :=
  match system? r,target? r with
  | some S,some (p,x) => dispatch alg _ S p x
  | _,_ => false

theorem runRaw_spec (r : RawInstance) :
    runRaw alg r = true ↔ r.2.1 = d ∧ Accepts r := by
  unfold runRaw Accepts
  cases system? r with
  | none => simp
  | some S =>
    cases target? r with
    | none => simp
    | some y => cases y; simp [dispatch_spec,and_assoc]

def run (w : List Bool) : Bool :=
  match decode w with
  | none => false
  | some r => runRaw alg r

theorem correct (w : List Bool) : run alg w = true ↔ language (some d) w := by
  unfold run language
  cases decode w <;> simp [runRaw_spec]

end AckermannBVASS.Pipeline
