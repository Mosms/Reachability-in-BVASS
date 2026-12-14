import WordParse
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

def RowAt (C : Codec α) (s : Bits) (f : Nat → Nat) (i : Nat) (x : α) :=
  (s.drop (f i)).head? = some true ∧
    C.read (s.drop (f i+1)) = some (x,s.drop (f (i+1)))

def Trace (C : Codec α) (s : Bits) (f : Nat → Nat) (n : Nat) :=
  (s.drop (f n)).head? = some false ∧ ∀ i < n, ∃ x, RowAt C s f i x

def shiftF (f : Nat → Nat) (i : Nat) := f (i+1)

theorem trace_sound (h : Trace C s f n) (l : n ≤ fuel) :
    ∃ xs, readRows C fuel (s.drop (f 0)) = some (xs,s.drop (f n+1)) ∧
      xs.length = n ∧ ∀ i (e : i < xs.length), RowAt C s f i xs[i] := by
  induction n generalizing f fuel with
  | zero =>
    have t := h.1
    rw [← List.drop_drop]
    cases e : s.drop (f 0) with
    | nil => simp [e] at t
    | cons b w =>
      simp [e] at t; subst b
      exact ⟨[],by simp [readRows],rfl,by simp⟩
  | succ n ih =>
    cases fuel with
    | zero => omega
    | succ k =>
      obtain ⟨x,u,v⟩ := h.2 0 (by omega)
      obtain ⟨xs,eq,len,m⟩ := ih (f := shiftF f) (fuel := k)
        ⟨h.1,fun i e => h.2 (i+1) (by omega)⟩ (by omega)
      refine ⟨x::xs,?_,by simp [len],?_⟩
      · rw [← List.drop_drop] at v
        cases e : s.drop (f 0) with
        | nil => simp [e] at u
        | cons b w =>
          simp [e] at u; subst b
          simp only [e,List.drop_succ_cons,List.drop_zero] at v
          simp [readRows,v,shiftF] at eq ⊢
          simp [eq]
      intro i l
      cases i with
      | zero => exact ⟨u,v⟩
      | succ i => exact m i (by simpa using l)

theorem trace_complete (h : Parses C A) {xs : List α} {t : Bits} {b : Nat}
    (bs : b ≤ s.length) (r : readRows C fuel (s.drop b) = some (xs,t)) :
    ∃ f, f 0 = b ∧ Trace C s f xs.length ∧ t = s.drop (f xs.length+1) ∧
      (∀ i < xs.length+1, f i ≤ s.length) ∧ xs.length ≤ fuel := by
  induction fuel generalizing b xs with
  | zero =>
    cases e : s.drop b with
    | nil => simp [e,readRows] at r
    | cons a w =>
      cases a <;> simp [e,readRows] at r
      obtain ⟨rfl,rfl⟩ := r
      exact ⟨fun _ => b,rfl,⟨by simp [e],by simp⟩,by rw [← List.drop_drop,e]; rfl,fun _ _ => bs,by simp⟩
  | succ k ih =>
    cases e : s.drop b with
    | nil => simp [e,readRows] at r
    | cons a w =>
      have drop : s.drop (b+1) = w := by rw [← List.drop_drop,e]; rfl
      cases a with
      | false =>
        simp [e,readRows] at r; obtain ⟨rfl,rfl⟩ := r
        exact ⟨fun _ => b,rfl,⟨by simp [e],by simp⟩,drop.symm,fun _ _ => bs,by simp⟩
      | true =>
        cases d : C.read w with
        | none => simp [e,readRows,d] at r
        | some z =>
          obtain ⟨x,u⟩ := z
          cases m : readRows C k u with
          | none => simp [e,readRows,d,m] at r
          | some z =>
            obtain ⟨ys,v⟩ := z
            simp [e,readRows,d,m] at r; obtain ⟨rfl,rfl⟩ := r
            obtain ⟨l,g⟩ := h.1 _ _ _ d
            have len := congrArg List.length e
            simp at len
            let j := b+1+(w.length-u.length)
            have eq : u = s.drop j := by unfold j; rw [← List.drop_drop,drop]; exact g
            rw [eq] at m
            obtain ⟨f,a,hf,endp,lim,count⟩ := ih (b := j) (by unfold j; omega) m
            let F : Nat → Nat := fun i => Nat.casesOn i b f
            refine ⟨F,rfl,⟨hf.1,?_⟩,endp,?_,by simpa using count⟩
            · intro i hi
              cases i with
              | zero =>
                refine ⟨x,by change (s.drop b).head? = _; simp [e],?_⟩
                change C.read (s.drop (b+1)) = some (x,s.drop (f 0))
                rw [drop,d,a,← eq]
              | succ i => exact hf.2 i (by simpa using hi)
            intro i hi
            cases i with
            | zero => exact bs
            | succ i => exact lim i (by simpa using hi)

end AckermannBVASS.ClockTM
