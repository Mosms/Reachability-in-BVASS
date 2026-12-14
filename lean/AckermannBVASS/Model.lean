import Lean

namespace AckermannBVASS

abbrev Vec (d : Nat) := Fin d → Nat
abbrev Effect (d : Nat) := Fin d → Int

def zero (d : Nat) : Vec d := fun _ => 0
def add (x y : Vec d) : Vec d := fun j => x j + y j
def intVec (x : Vec d) : Effect d := fun j => x j
def addEffect (x y : Effect d) : Effect d := fun j => x j + y j
def negEffect (x : Effect d) : Effect d := fun j => -x j

def dominates (x y : Vec d) : Prop := ∀ j, y j ≤ x j

def sumList (xs : List (Vec d)) : Vec d := fun j => (xs.map (fun x => x j)).sum

def equation (a : Effect d) (z : Vec d) (xs : List (Vec d)) (y : Vec d) : Prop :=
  ∀ j, (y j : Int) = a j + (z j : Int) + (sumList xs j : Int)

structure Transition (Q : Type) (d : Nat) where
  children : List Q
  update : Effect d
  target : Q

/-- Finite table of rules, with a set of independent nonnegative summands at each rule. -/
structure System (Q : Type) (d : Nat) where
  rules : List (Transition Q d × (Vec d → Prop))

inductive Tree (d : Nat) (Q : Type) where
  | node (rule : Transition Q d) (choice : Vec d) (output : Vec d) (children : List (Tree d Q))

namespace Tree

def root : Tree d Q → Q × Vec d
  | .node τ _ x _ => (τ.target, x)

def Valid (S : System Q d) (t : Tree d Q) : Prop :=
  match t with
  | .node τ z x ts =>
    (∃ X, (τ,X) ∈ S.rules ∧ X z) ∧
    ts.map (fun t => t.root.1) = τ.children ∧
    equation τ.update z (ts.map (fun t => t.root.2)) x ∧
    ∀ u ∈ ts, Valid S u
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem ‹_ ∈ _›
  simp_all
  omega

def height (t : Tree d Q) : Nat :=
  match t with
  | .node _ _ _ ts => 1 + (ts.attach.map (fun u => height u.val)).foldl max 0
termination_by sizeOf t
decreasing_by
  have h := List.sizeOf_lt_of_mem u.property
  simp_all
  omega

theorem valid_child {S : System Q d} {τ : Transition Q d} {z x : Vec d}
    {ts : List (Tree d Q)} (hv : Valid S (.node τ z x ts)) (h : u ∈ ts) :
    Valid S u := by
  rw [Valid] at hv
  exact hv.2.2.2 _ h

end Tree

def Reach (S : System Q d) (q : Q) (x : Vec d) : Prop :=
  ∃ t : Tree d Q, t.root = (q,x) ∧ t.Valid S

/-- The paper's cofinality condition. -/
def Cofinal (S : System Q d) (q : Q) : Prop :=
  ∀ b, ∃ x, Reach S q x ∧ dominates x b

structure PlainSystem (Q : Type) (d : Nat) where
  rules : List (Transition Q d)

def PlainSystem.labelled (S : PlainSystem Q d) : System Q d :=
  ⟨S.rules.map (fun τ => (τ, fun x => x = zero d))⟩

/-- A labelled unary graph. An ordinary VASS uses a singleton zero label. -/
structure Edge (Q : Type) (d : Nat) where
  source : Q
  target : Q
  update : Effect d

abbrev Graph (Q : Type) (d : Nat) := List (Edge Q d × (Vec d → Prop))

def step (G : Graph Q d) (p q : Q) (x y : Vec d) : Prop :=
  ∃ a X z, (⟨p,q,a⟩,X) ∈ G ∧ X z ∧
    ∀ j, (y j : Int) = (x j : Int) + a j + (z j : Int)

inductive Path (G : Graph Q d) : Q → Vec d → Q → Vec d → Prop where
  | nil : Path G p x p x
  | cons : step G p q x y → Path G q y r z → Path G p x r z

namespace Path

theorem trans {G : Graph Q d} (h : Path G p x q y) (k : Path G q y r z) :
    Path G p x r z := by
  induction h with
  | nil => exact k
  | cons edge _ ih => exact .cons edge (ih k)

theorem step_of_step {G : Graph Q d} (h : step G p q x y) (v : Vec d) :
    step G p q (add x v) (add y v) := by
  obtain ⟨a,X,z,hr,hz,h⟩ := h
  refine ⟨a,X,z,hr,hz,?_⟩
  intro j
  have hj := h j
  unfold add
  omega

theorem add_buffer {G : Graph Q d} (h : Path G p x q y) (v : Vec d) :
    Path G p (add x v) q (add y v) := by
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact .cons (step_of_step step _) ih

end Path

end AckermannBVASS
