import AckermannBVASS.PathFormula
import AckermannBVASS.Demands

namespace AckermannBVASS

/-- The semantic conclusion of Theorem 2.1. The effective level bound is
    an additional statement about an algorithm for producing the finite data. -/
def PathFormulaColourClosure : Prop :=
  ∀ d (F : PathFormula d), ∃ C : List (TailColour F.holds), ColourCover F.holds C

structure LabelledRule (Q : Type) (d : Nat) where
  transition : Transition Q d
  label : PathFormula d

def labelledSystem (rs : List (LabelledRule Q d)) : System Q d :=
  ⟨rs.map fun r => (r.transition, r.label.holds)⟩

/-- The definability conclusion of Theorem 2.2, separately from construction and cost. -/
def RootPathFormulaClosure : Prop :=
  ∀ d D size (rs : List (LabelledRule (Fin size) d)), d ≤ D →
    (∀ r ∈ rs, r.label.BoundedDimension D) →
    ∀ p : Fin size, ∃ F : PathFormula d,
      F.BoundedDimension D ∧ ∀ x, F.holds x ↔ Reach (labelledSystem rs) p x

inductive Tree.Subtree {d : Nat} {Q : Type} : Tree d Q → Tree d Q → Prop where
  | self (t : Tree d Q) : Subtree t t
  | descend {u v : Tree d Q} {ts : List (Tree d Q)}
      {τ : Transition Q d} {z x : Vec d} :
      v ∈ ts → Subtree u v → Subtree u (.node τ z x ts)

/-- Structural pruning as in §6.2. The retained rule and label are identical.
    Recomputed output vectors may change. -/
inductive Tree.Pruning : Tree d Q → Tree d Q → Prop where
  | retain : Pointwise Pruning ts us → Pruning (.node τ z x ts) (.node τ z y us)
  | skip : Subtree t v → t.root.1 = v.root.1 → Pruning t u → Pruning v u

def maxNegative {Q : Type} {S : System Q d} (W : Nat) : Prop :=
  ∀ pair ∈ S.rules, ∀ j, -(W : Int) ≤ pair.1.update j

def norm (x : Vec d) : Nat := (List.ofFn x).foldl max 0

def PruningBound : Prop :=
  ∀ d q (S : System (Fin q) d) W, 1 ≤ W → maxNegative (S := S) W →
    ∀ (t : Tree d (Fin q)) (b : Vec d), t.Valid S → dominates t.root.2 b →
      ∃ u, t.Pruning u ∧ u.Valid S ∧ dominates u.root.2 b ∧
        u.height ≤ (max 2 (max q (max (norm b) W)))^(12*2^d)

end AckermannBVASS
