import WordBits
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

abbrev Rep (α : Type) := (W : World) → (W → α) → Prop
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}

def Parses (C : Codec α) (A : Rep α) :=
  (∀ w a r, C.read w = some (a,r) → r.length ≤ w.length ∧ r = w.drop (w.length-r.length)) ∧
  ∀ {W : World} {w : W → Bits}, BB W w → ∀ (R : W → α → Bits → Prop),
    (∀ {Y : World} (p : Sub Y W) (a : Y → α) (r : Y → Bits),
      (∀ y, C.read (w (p y)) = some (a y,r y)) → A Y a → BB Y r →
        PB Y (fun y => R (p y) (a y) (r y))) →
    PB W (fun x => ∃ a r, C.read (w x) = some (a,r) ∧ R x a r)

def product (A : Rep α) (B : Rep β) : Rep (α × β) :=
  fun Y f => A Y (fun y => (f y).1) ∧ B Y (fun y => (f y).2)

def Stable (A : Rep α) :=
  ∀ {W Y : World} {a : W → α}, A W a → (p : Sub Y W) → A Y (fun y => a (p y))

theorem Stable.prod (h : Stable A) (g : Stable B) : Stable (product A B) :=
  fun u p => ⟨h u.1 p,g u.2 p⟩

theorem pair_read (w : Bits) (a : α × β) (r : Bits) :
    (pairCode C D).read w = some (a,r) ↔
      ∃ t, C.read w = some (a.1,t) ∧ D.read t = some (a.2,r) := by
  cases a
  cases e : C.read w with
  | none => simp [pairCode,e]
  | some z =>
    cases z with
    | mk u t =>
      cases g : D.read t <;> simp [pairCode,e,g] <;> grind

theorem Parses.prod (h : Parses C A) (g : Parses D B) (s : Stable A) :
    Parses (pairCode C D) (product A B) := by
  constructor
  · intro w a r e
    obtain ⟨t,u,v⟩ := pair_read _ _ _ |>.mp e
    obtain ⟨l,f⟩ := h.1 _ _ _ u
    obtain ⟨m,b⟩ := g.1 _ _ _ v
    refine ⟨by omega,b.trans ?_⟩
    conv => lhs; arg 2; rw [f]
    rw [List.drop_drop,show w.length-t.length+(t.length-r.length) = w.length-r.length by omega]
  intro W w u R k
  apply (h.2 u (fun x a t => ∃ b r, D.read t = some (b,r) ∧ R x (a,b) r) ?_).ext
  · intro x
    simp only [pair_read]
    constructor
    · rintro ⟨a,t,e,b,r,m,y⟩
      exact ⟨(a,b),r,⟨t,e,m⟩,y⟩
    rintro ⟨⟨a,b⟩,r,⟨t,e,m⟩,y⟩
    exact ⟨a,t,e,b,r,m,y⟩
  intro Y p a t e ha ht
  apply g.2 ht (fun y b r => R (p y) (a y,b) r)
  intro Z q b r m hb hr
  exact k (p.comp q) (fun z => (a (q z),b z)) r
    (fun z => (pair_read ..).mpr ⟨_,e (q z),m z⟩) ⟨s ha q,hb⟩ hr

end AckermannBVASS.ClockTM

