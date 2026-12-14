import AckermannBVASS.Model
import BoundedOne.Complexity.Turing
import BoundedOne.Complexity.TuringInput

namespace AckermannBVASS.Encoding

open BoundedOne.TuringInput

abbrev RawRule := List Nat × List Int × Nat
abbrev RawInstance := Nat × Nat × List RawRule × Nat × List Nat

/-- State count, dimension, rule table, target state and target vector. -/
def codec : Codec RawInstance :=
  let rule := pairCode (listCode natCode) (pairCode (listCode intCode) natCode)
  pairCode natCode (pairCode natCode (pairCode (listCode rule)
    (pairCode natCode (listCode natCode))))

def decode (w : Bits) : Option RawInstance := do
  let (raw,tail) ← codec.read w
  if tail.isEmpty then some raw else none

@[simp] theorem decode_encode (r : RawInstance) : decode (codec.put r) = some r := by
  have law := codec.roundtrip r []
  simp only [List.append_nil] at law
  simp [decode, law]

def transition? (states d : Nat) (row : RawRule) : Option (Transition Nat d) :=
  if h : row.2.1.length = d then
    if row.2.2 < states ∧ ∀ q ∈ row.1, q < states then
      some ⟨row.1, fun j => row.2.1[j.val]'(by rw [h]; exact j.isLt), row.2.2⟩
    else none
  else none

def system? (r : RawInstance) : Option (PlainSystem Nat r.2.1) :=
  (r.2.2.1.mapM (transition? r.1 r.2.1)).map PlainSystem.mk

def target? (r : RawInstance) : Option (Nat × Vec r.2.1) :=
  if h : r.2.2.2.2.length = r.2.1 then
    if r.2.2.2.1 < r.1 then
      some (r.2.2.2.1, fun j => r.2.2.2.2[j.val]'(by rw [h]; exact j.isLt))
    else none
  else none

def Accepts (r : RawInstance) : Prop :=
  ∃ S q x, system? r = some S ∧ target? r = some (q,x) ∧ Reach S.labelled q x

def language (dimension : Option Nat) : BoundedOne.Turing.Language :=
  fun w => ∃ r, decode w = some r ∧ (∀ d, dimension = some d → r.2.1 = d) ∧ Accepts r

theorem language_encode (dimension : Option Nat) (r : RawInstance) :
    language dimension (codec.put r) ↔
      (∀ d, dimension = some d → r.2.1 = d) ∧ Accepts r := by
  simp [language]

end AckermannBVASS.Encoding
