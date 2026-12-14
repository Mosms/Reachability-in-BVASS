import Rebase

namespace AckermannBVASS.Marks
open Rank Batch

def tag (p : Fin q) (c : Bool) : Fin (q+q) := if c then Fin.natAdd q p else p.castAdd q
def state (p : Fin (q+q)) : Fin q := Fin.addCases id id p
def bit (p : Fin (q+q)) : Bool := Fin.addCases (fun _ : Fin q => false) (fun _ : Fin q => true) p

@[simp] theorem state_tag (p : Fin q) (c : Bool) : state (tag p c) = p := by
  cases c <;> simp only [state,tag,Bool.false_eq_true,↓reduceIte,Fin.addCases_left,Fin.addCases_right,id_eq]
@[simp] theorem bit_tag (p : Fin q) (c : Bool) : bit (tag p c) = c := by
  cases c <;> simp only [bit,tag,Bool.false_eq_true,↓reduceIte,Fin.addCases_left,Fin.addCases_right]

def restricted (G : Grammar (Fin q) d) (h : Nat) (p r : Fin (q+q)) (a : Effect d) :=
  edge G h (state p) (state r) a

abbrev Run (q d : Nat) := Tree d (Fin (q+q))

inductive Marked (S : System (Fin (q+q)) d) (G : Grammar (Fin q) d) (h : Nat) : Run q d → Prop
  | node {τ : Transition (Fin (q+q)) d} {z x ts}
      (valid : (Tree.node τ z x ts).Valid S)
      (child : ∀ u ∈ ts, Marked S G h u)
      (up : ∀ u ∈ ts, bit u.root.1 = true → bit τ.target = true)
      (step : ∀ u ∈ ts, bit u.root.1 = bit τ.target →
        ∃ a, restricted G h u.root.1 τ.target a ∧ intVec x = addEffect (intVec u.root.2) a)
      : Marked S G h (.node τ z x ts)

variable {S : System (Fin (q+q)) d} {G : Grammar (Fin q) d} {t u : Run q d}

theorem valid (h : Marked S G k t) : t.Valid S := by
  cases h with | node v => exact v

theorem monotone (m : Marked S G h t) (sub : u.Subtree t) :
    (bit u.root.1 = true → bit t.root.1 = true) ∧
    (bit u.root.1 = bit t.root.1 →
      Executes (restricted G h) u.root.1 t.root.1 u.root.2 t.root.2) := by
  induction sub with
  | self => exact ⟨id,fun _ => ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩⟩
  | @descend v ts τ z x mem _ ih =>
    cases m with
    | node _ kids up step =>
      obtain ⟨inc,path⟩ := ih (kids v mem)
      have rise := up v mem
      refine ⟨fun a => rise (inc a),?_⟩
      change bit u.root.1 = bit τ.target → Executes (restricted G h) _ τ.target _ x
      intro eq
      have e : bit v.root.1 = bit τ.target := by
        cases he : bit v.root.1 <;> cases hh : bit τ.target <;> simp_all
      obtain ⟨a,edge,value⟩ := step v mem e
      apply Executes.append (path (eq.trans e.symm))
      refine ⟨[a],.cons edge .nil,.cons (fun _ => Int.natCast_nonneg _) ?_⟩
      rw [value]
      exact .nil (value ▸ (show ∀ j, 0 ≤ intVec x j from fun _ => Int.natCast_nonneg _))

theorem marked_layout (pr : t.Pruning u) (m : Marked S G k t) :
    ∃ L, Layout (restricted G k) u L ∧ Trace (blank d) (full L) (intVec t.root.2) := by
  apply layout_with (Marked S G k) _ (fun _ h => valid h) _ _ pr m
  · intro τ z x ts h
    cases h with | node _ kids => exact kids
  · intro a v sub eq hv
    have path := (monotone hv sub).2 (congrArg bit eq)
    rwa [← eq] at path

end AckermannBVASS.Marks
