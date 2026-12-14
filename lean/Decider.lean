import Certificates
import Search

namespace AckermannBVASS.Search
open Encoding Invariant

def negative (d h : Nat) (w : List Bool) : Bool :=
  match decode w with
  | none => true
  | some r =>
    if r.2.1 = d then
      match system? r, target? r with
      | some S, some (p,x) => refute S p x h
      | _,_ => true
    else true

def RejectsBy (d : Nat) (w : List Bool) (P : ∀ e, PlainSystem Nat e → Nat → Vec e → Prop) :=
  ∀ r, decode w = some r → r.2.1 = d →
    ∀ S p x, system? r = some S → target? r = some (p,x) → P _ S p x

theorem negative_iff (d h : Nat) (w : List Bool) :
    negative d h w = true ↔ RejectsBy d w (fun _ S p x => refute S p x h = true) := by
  unfold negative RejectsBy
  cases decode w with
  | none => simp
  | some r =>
    by_cases eq : r.2.1 = d
    · cases hs : system? r <;> cases ht : target? r <;> simp [eq,hs,ht]
      constructor
      · rintro a _ _ _ rfl rfl
        exact a
      · exact fun h => h _ _ _ rfl (Prod.eta _).symm
    · simp [eq]

theorem negative_sound (bad : negative d h w = true) : ¬ language (some d) w := by
  rintro ⟨r,ok,dim,S,p,x,hs,hx,run⟩
  exact refute_sound ((negative_iff ..).mp bad r ok (dim d rfl) S p x hs hx) run

def NegativeCertificate (d : Nat) (w : List Bool) :=
  RejectsBy d w (fun _ S p x => ∃ I, separates S p x I = true)

theorem negative_complete (cert : NegativeCertificate d w) :
    ∃ b, ∀ h ≥ b, negative d h w = true := by
  unfold NegativeCertificate RejectsBy at cert
  unfold negative
  cases hw : decode w with
  | none => exact ⟨0,by simp⟩
  | some r =>
    by_cases eq : r.2.1 = d
    · cases hs : system? r with
      | none => exact ⟨0,by simp [eq,hs]⟩
      | some S =>
        cases ht : target? r with
        | none => exact ⟨0,by simp [eq,hs,ht]⟩
        | some z =>
          obtain ⟨p,x⟩ := z
          obtain ⟨I,hI⟩ := cert r hw eq S p x hs ht
          obtain ⟨b,hb⟩ := refute_complete hI
          exact ⟨b,fun h hh => by simpa only [ite_eq_left eq,hs,ht] using hb h hh⟩
    · exact ⟨0,by simp [eq]⟩

theorem negative_certificate (bad : negative d h w = true) : NegativeCertificate d w := by
  intro r ok dim S p x hs hx
  have b := (negative_iff ..).mp bad r ok dim S p x hs hx
  obtain ⟨I,_,sep⟩ := List.any_eq_true.mp b
  exact ⟨I,sep⟩

/-- A finite search stage. A negative result always requires a verified
    inductive invariant or an invalid input. -/
def stage (d h : Nat) (w : List Bool) : Option Bool :=
  if test d h w then some true
  else if negative d h w then some false else none

theorem stage_correct (out : stage d h w = some a) : a = true ↔ language (some d) w := by
  unfold stage at out
  split at out
  · rename_i hit
    cases out
    exact iff_of_true rfl (sound hit)
  · split at out
    · rename_i miss
      cases out
      exact iff_of_false (by decide) (negative_sound miss)
    · contradiction

theorem stage_yes (d : Nat) (w : List Bool) :
    language (some d) w ↔ ∃ b, ∀ h ≥ b, stage d h w = some true := by
  constructor
  · intro yes
    obtain ⟨b,hb⟩ := complete yes
    exact ⟨b,fun h hh => by simp [stage,hb h hh]⟩
  · rintro ⟨b,hb⟩
    exact (stage_correct (hb b (Nat.le_refl b))).mp rfl

theorem stage_no (d : Nat) (w : List Bool) :
    NegativeCertificate d w ↔ ∃ b, ∀ h ≥ b, stage d h w = some false := by
  constructor
  · intro cert
    obtain ⟨b,hb⟩ := negative_complete cert
    refine ⟨b,fun h hh => ?_⟩
    have no : ¬ test d h w = true := fun yes => negative_sound (hb h hh) (sound yes)
    simp [stage,no,hb h hh]
  · rintro ⟨b,hb⟩
    have z := hb b (Nat.le_refl b)
    unfold stage at z
    split at z
    · contradiction
    · split at z
      · exact negative_certificate (by assumption : negative d b w = true)
      · contradiction

end AckermannBVASS.Search
