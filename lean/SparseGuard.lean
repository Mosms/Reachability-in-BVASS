import SparseUnroll
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}
open Spine Relations Invariant Scheme
variable {U : Unary.Input D d q}

def insist (F : Form D m) (G : Form D d) (v : Vec d) :=
  F.join G (zeros (fun i : Fin d => (coord (i.natAdd m)).add
    (AffineTerm.const _ (-(v i : Int))))) (Fin.castAdd d)

theorem insist_spec (F : Form D m) (G : Form D d) (v : Vec d) (x : Vec m) :
    (insist F G v).atVec x ↔ F.atVec x ∧ G.atVec v := by
  simp only [insist,Form.join_spec,zeros_iff,AffineTerm.value_add,coord_eval,
    AffineTerm.value_const,pack_r]
  constructor
  · rintro ⟨w,y,⟨a,b⟩,h,rfl⟩
    have e : y = v := funext fun i => by have := h i; omega
    subst y
    exact ⟨by rw [show project (Fin.castAdd d) (pack w v) = w from funext fun i => pack_l ..]; exact a,b⟩
  · rintro ⟨a,b⟩
    exact ⟨x,v,⟨a,b⟩,fun i => by omega,funext fun i => (pack_l ..).symm⟩

abbrev Guess (D d q : Nat) := Unary.Row D d q × Vec d

def guardList (F : Form D m) : List (Guess D d q) → Form D m
  | [] => F
  | h::t => insist (guardList F t) h.1.label h.2

theorem guards (F : Form D m) (L : List (Guess D d q)) (x : Vec m) :
    (guardList F L).atVec x ↔ F.atVec x ∧ ∀ g ∈ L, g.1.label.atVec g.2 := by
  induction L with
  | nil => simp [guardList]
  | cons h t ih =>
    rw [guardList,insist_spec,ih,List.forall_mem_cons]
    simp [and_comm,and_left_comm]

def guesses (U : Unary.Input D d q) (W K : Nat) :=
  U.flatMap fun t => ((boxVectors (K+W) d).filter (fun v =>
    decide (∀ i, t.edge.update i + (v i : Int) ≤ (K : Int)))).map fun v => (t,v)

def guessed (L : List (Guess D d q)) : OrdinaryVASS d :=
  ⟨q,L.map fun g => ⟨g.1.edge.source,g.1.edge.target,
    addEffect g.1.edge.update (intVec g.2)⟩⟩

def segments (U : Unary.Input D d q) (W K : Nat) (le : d ≤ D) : Matrix D d q :=
  fun p r => Form.union (subsets (guesses U W K)) fun L =>
    guardList (path (guessed L) p r le) L

theorem subset_sub {L P : List α} (h : L ∈ subsets P) : L.Sublist P := by
  induction P generalizing L with
  | nil => simp [subsets] at h; subst L; exact .slnil
  | cons a P ih =>
    rcases List.mem_append.mp h with u | v
    · exact .cons a (ih u)
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp v
    exact .cons_cons a (ih m)

end AckermannBVASS.Joint.Effective.Geometric
