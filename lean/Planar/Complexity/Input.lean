import Planar.Model.Grammar
import BoundedOne.Complexity.TuringInput

namespace Planar.Input

open BoundedOne.TuringInput

private def readStates : Bits → Option (Nat × Bits)
  | [] => none
  | false :: t => some (0,t)
  | true :: t => do
    let (n,rest) ← readStates t
    return (n+1,rest)

/-- State declarations take one bit each; all counter entries and state indices are binary. -/
def stateCode : Codec Nat where
  put n := List.replicate n true ++ [false]
  read := readStates
  roundtrip := by
    intro n tail
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.cons_append,readStates,ih]; rfl

abbrev Unary := Nat × Update × Nat
abbrev Fork := Nat × Nat × Update × Nat
abbrev Fields := Nat × List Config × List Unary × List Fork × Config

def fields : Codec Fields :=
  let point := pairCode natCode natCode
  let config := pairCode natCode point
  let effect := pairCode intCode intCode
  let unary := pairCode natCode (pairCode effect natCode)
  let fork := pairCode natCode unary
  pairCode stateCode (pairCode (listCode config) (pairCode (listCode unary)
    (pairCode (listCode fork) config)))

def encode (g : System) (target : Config) : Bits :=
  fields.put (g.states,g.facts,g.unary,g.fork,target)

def valid (g : System) (target : Config) : Bool :=
  target.1 < g.states && g.facts.all (fun t => t.1 < g.states) &&
    g.unary.all (fun (p,_,q) => p < g.states && q < g.states) &&
    g.fork.all (fun (p,r,_,q) => p < g.states && r < g.states && q < g.states)

def parse (w : Bits) : Option (System × Config) := do
  let ((states,facts,unary,fork,t),tail) ← fields.read w
  let g : System := ⟨states,facts,unary,fork⟩
  if tail.isEmpty && valid g t && encode g t == w then return (g,t) else none

theorem parse_encode (g : System) (t : Config) (h : valid g t=true) :
    parse (encode g t) = some (g,t) := by
  have law := fields.roundtrip (g.states,g.facts,g.unary,g.fork,t) []
  simp only [List.append_nil] at law
  cases g
  simp_all [parse,encode]

theorem parse_iff : parse w = some (g,t) ↔ valid g t = true ∧ w = encode g t := by
  refine ⟨?_,fun ⟨h,e⟩ => e ▸ parse_encode g t h⟩
  unfold parse
  cases h : fields.read w with
  | none => simp
  | some item =>
    obtain ⟨⟨q,fs,us,bs,z⟩,rest⟩ := item
    dsimp only [Bind.bind,Option.bind]
    split
    next yes =>
      intro e
      simp only [Bool.and_eq_true,beq_iff_eq] at yes
      obtain ⟨⟨_,ok⟩,enc⟩ := yes
      cases e
      exact ⟨ok,enc.symm⟩
    next => simp

def language (w : Bits) : Prop := ∃ g t, parse w=some (g,t) ∧ Reach g t

theorem language_encode (h : valid g t=true) : language (encode g t) ↔ Reach g t := by
  refine ⟨?_,fun r => ⟨g,t,parse_encode g t h,r⟩⟩
  rintro ⟨g',t',h',r⟩
  rw [parse_encode g t h] at h'
  cases h'
  exact r

theorem states_le_length (g : System) (t : Config) : g.states ≤ (encode g t).length := by
  simp [encode, fields, pairCode,stateCode]

end Planar.Input
