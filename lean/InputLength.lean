import AckermannBVASS.Encoding
namespace AckermannBVASS.Encoding
open BoundedOne.TuringInput

def Short (C : Codec α) := ∀ w x t, C.read w = some (x,t) →
  (C.put x).length + t.length ≤ w.length

theorem shortNat : Short natCode := by
  intro w
  induction w using readNat.induct with
  | case1 t =>
    intro x v h
    change some (0,t) = some (x,v) at h
    cases h; simp [natCode,natWord,Nat.add_comm]
  | case2 b t ih =>
    intro x v h
    change readNat _ = _ at h
    rw [readNat] at h
    cases e : readNat t with
    | none => simp [e] at h
    | some z =>
      obtain ⟨n,u⟩ := z
      have le := ih n u e
      simp [e] at h
      change (natWord n).length + u.length ≤ t.length at le
      obtain ⟨rfl,rfl⟩ := h
      change (natWord _).length + _ ≤ _
      rw [natWord,show (2*n+(if b then 1 else 0))/2 = n by split <;> omega]
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> split <;> simp <;> omega
  | case3 w h g =>
    intro x v e
    change readNat _ = _ at e
    cases w with
    | nil => contradiction
    | cons b t =>
      cases b with
      | false => exact False.elim (h t rfl)
      | true =>
        cases t with
        | nil => contradiction
        | cons c t => exact False.elim (g c t rfl)

theorem shortPair {f : Codec α} {g : Codec β} (a : Short f) (b : Short g) : Short (pairCode f g) := by
  rintro w ⟨x,y⟩ t h
  cases e : f.read w with
  | none => simp [pairCode,e] at h
  | some z =>
    obtain ⟨u,v⟩ := z
    cases d : g.read v with
    | none => simp [pairCode,e,d] at h
    | some r =>
      obtain ⟨p,q⟩ := r
      simp [pairCode,e,d] at h
      obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      have := a w u v e
      have := b v p q d
      simp [pairCode]; omega

theorem shortRows {f : Codec α} (a : Short f) (k : Nat) (w : Bits) (xs : List α) (t : Bits)
    (h : readRows f k w = some (xs,t)) : (rows f xs).length + t.length ≤ w.length := by
  induction k generalizing w xs with
  | zero =>
    cases w with
    | nil => contradiction
    | cons b w => cases b <;> simp [readRows] at h; obtain ⟨rfl,rfl⟩ := h; simp [rows,Nat.add_comm]
  | succ k ih =>
    cases w with
    | nil => contradiction
    | cons b w =>
      cases b with
      | false => simp [readRows] at h; obtain ⟨rfl,rfl⟩ := h; simp [rows,Nat.add_comm]
      | true =>
        cases e : f.read w with
        | none => simp [readRows,e] at h
        | some z =>
          obtain ⟨x,v⟩ := z
          cases g : readRows f k v with
          | none => simp [readRows,e,g] at h
          | some r =>
            obtain ⟨l,u⟩ := r
            simp [readRows,e,g] at h
            obtain ⟨rfl,rfl⟩ := h
            have := a w x v e
            have := ih v l g
            simp [rows,Nat.add_comm]; omega

theorem shortList {f : Codec α} (a : Short f) : Short (listCode f) :=
  fun w x t h => shortRows a w.length w x t h

theorem shortInt : Short intCode := by
  intro w x t h
  cases w with
  | nil => contradiction
  | cons b w =>
    cases e : readNat w with
    | none => simp [intCode,e] at h
    | some z =>
      obtain ⟨n,v⟩ := z
      have le := shortNat w n v e
      change (natWord n).length + v.length ≤ w.length at le
      cases b <;> simp [intCode,e] at h <;> obtain ⟨rfl,rfl⟩ := h <;> simp [intCode] <;> omega

theorem shortCodec : Short codec :=
  shortPair shortNat (shortPair shortNat (shortPair
    (shortList (shortPair (shortList shortNat) (shortPair (shortList shortInt) shortNat)))
    (shortPair shortNat (shortList shortNat))))

theorem decode_size (h : decode w = some r) : (codec.put r).length ≤ w.length := by
  cases e : codec.read w with
  | none => simp [decode,e] at h
  | some z =>
    obtain ⟨v,t⟩ := z
    cases t with
    | cons => simp [decode,e] at h
    | nil =>
      simp [decode,e] at h
      subst r
      simpa using shortCodec w v [] e

end AckermannBVASS.Encoding
