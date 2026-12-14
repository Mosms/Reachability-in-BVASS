import Executable
import Search

namespace AckermannBVASS.Search
open Encoding

theorem closed {S : PlainSystem Nat d} {A : List (Entry d)}
    (h : ∀ z ∈ step S A, z ∈ A) (n : Nat) : ∀ z ∈ table S n, z ∈ A := by
  induction n with
  | zero => simp [table]
  | succ n ih =>
    intro z m
    rw [table,List.mem_eraseDups,step_iff] at m
    obtain ⟨r,hr,ys,hy,rest⟩ := m
    exact h z (step_iff.mpr ⟨r,hr,ys,fun y m => ih y (hy y m),rest⟩)

theorem stable {S : PlainSystem Nat d} {A : List (Entry d)}
    (h : ∀ z ∈ step S A, z ∈ A) (r : Reach S.labelled p x) : (p,x) ∈ A := by
  obtain ⟨t,e,v⟩ := r
  exact closed h t.height _ (table_iff.mpr ⟨t,e,v,Nat.le_refl _⟩)

def probe (S : PlainSystem Nat d) (z : Entry d) (n : Nat) : Option Bool :=
  let A := table S n
  if z ∈ A then some true
  else if (step S A).all (fun y => decide (y ∈ A)) then some false
  else none

theorem probe_spec (S : PlainSystem Nat d) (z : Entry d) (n : Nat)
    (h : probe S z n = some a) : a = true ↔ Reach S.labelled z.1 z.2 := by
  unfold probe at h
  dsimp only at h
  split at h
  · rename_i hit
    obtain ⟨t,e,v,_⟩ := table_iff.mp hit
    exact ⟨fun _ => ⟨t,e,v⟩,fun _ => (Option.some.inj h).symm⟩
  · rename_i miss
    split at h
    · rename_i fixpoint
      have inc := List.all_eq_true.mp fixpoint
      exact ⟨by simp [← Option.some.inj h],fun r =>
        False.elim (miss (stable (fun y m => of_decide_eq_true (inc y m)) r))⟩
    · contradiction

def checked (d n : Nat) (w : List Bool) : Bool :=
  match decode w with
  | none => false
  | some r =>
    if r.2.1 = d then
      match system? r,target? r with
      | some S,some z =>
        match probe S z n with
        | some a => a
        | none => LinearBVASS.decideWord d w
      | _,_ => false
    else false

theorem checked_spec (d n : Nat) (w : List Bool) :
    checked d n w = true ↔ language (some d) w := by
  unfold checked
  cases e : decode w with
  | none => simp [language,e]
  | some r =>
    by_cases he : r.2.1 = d
    · simp only [he,↓reduceIte]
      cases s : system? r <;> cases t : target? r <;> try simp [language,e,he,Accepts,s,t]
      rename_i S z
      cases z with
      | mk p x =>
        cases h : probe S (p,x) n with
        | none => simpa [language,e,he,Accepts,s,t] using LinearBVASS.decideWord_correct d w
        | some a =>
          rw [show a = true ↔ Reach S.labelled p x from probe_spec _ _ _ h]
          simp only [Prod.mk.injEq]
          exact ⟨fun v => ⟨p,x,⟨rfl,rfl⟩,v⟩,by rintro ⟨_,_,⟨rfl,rfl⟩,v⟩; exact v⟩
    · simp [language,e,he]

end AckermannBVASS.Search
