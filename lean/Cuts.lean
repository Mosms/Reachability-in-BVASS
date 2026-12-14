import Activation

namespace AckermannBVASS.Siblings
open Rank Rows

inductive Cut (G : Grammar Q d) (stop keep : Q → Vec d → Prop) : Q → Vec d → Prop
  | cut : stop p x → Cut G stop keep p x
  | start : keep p x → G.base p x → Cut G stop keep p x
  | one : keep r z → G.unary p r a → Cut G stop keep p x →
      (∀ j, (z j : Int) = (x j : Int) + a j) → Cut G stop keep r z
  | two : keep r z → (G.pair p s r a ∨ G.pair s p r a) →
      Cut G stop keep p x → Cut G stop keep s y →
      (∀ j, (z j : Int) = (x j : Int) + y j + a j) → Cut G stop keep r z

theorem Cut.weaken {G : Grammar Q d} (t : Cut G stop keep p x)
    (inc : ∀ p x, keep p x → larger p x) : Cut G stop larger p x := by
  induction t with
  | cut h => exact .cut h
  | start h b => exact .start (inc _ _ h) b
  | one h e _ eq ih => exact .one (inc _ _ h) e ih eq
  | two h e _ _ eq l r => exact .two (inc _ _ h) e l r eq

abbrev roots (T : Table D d q) := grammar (system T) (fun _ _ => False)

theorem Cut.sound {T : Table D d q} (t : Cut (roots T) stop keep p x)
    (safe : ∀ p x, stop p x → Reach (system T) p x) : Reach (system T) p x := by
  induction t with
  | cut h => exact safe _ _ h
  | start _ b => exact Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim) (.start b)
  | one _ e _ eq ih =>
    obtain ⟨u,rt,hv⟩ := ih
    apply applyRule e [u] (by simp [rt]) (by simp [hv])
    intro j
    have := eq j
    simp [sumList,rt]
    omega
  | two _ e _ _ eq l r =>
    rcases e with h | h
    · exact Rank.join h l r eq
    · exact Rank.join h r l (fun j => by have := eq j; omega)

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (H : Nat) (stop : Fin q → Vec d → Prop)

def inside (sel : Fin n → Fin d) (H : Nat) (x : Vec d) := ∀ j, x (sel j) ≤ H
def listed (sel : Fin n → Fin d) (M : List (Mark q n)) (p : Fin q) (x : Vec d) :=
  BasisCovers M (p,project sel x)

def retained (M : List (Mark q n)) (p : Fin q) (x : Vec d) :=
  inside sel H x ∧ Fails solve sel T M b p x ∧ ¬ stop p x

structure Stage (L M : List (Mark q n)) : Prop where
  stable : Stable solve sel T b L M
  outside : ∀ p x, Reach (system T) p x → ¬ inside sel H x → listed sel M p x
  small : ∀ p x, Reach (system T) p x → Fails solve sel T M b p x → ¬ stop p x → inside sel H x
  eligible : ∀ p x, Reach (system T) p x → inside sel H x → (p,project sel x) ∈ L
  init : ∀ p x, inside sel H x → Cut (roots T) stop (fun _ => inside sel H) p x → listed sel M p x

variable {solve sel T b H stop} {L M : List (Mark q n)}

def Account (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (H : Nat) (stop : Fin q → Vec d → Prop) (M : List (Mark q n))
    (p : Fin q) (x : Vec d) :=
  listed sel M p x ∧ (Fails solve sel T M b p x →
    Cut (roots T) stop (retained solve sel T b H stop M) p x)

theorem account (s : Stage solve sel T b H stop L M) (run : Reach (system T) p x)
    (make : retained solve sel T b H stop M p x →
      Cut (roots T) stop (retained solve sel T b H stop M) p x) :
    Account solve sel T b H stop M p x := by
  classical
  have cut (fail : Fails solve sel T M b p x) : Cut (roots T) stop
      (retained solve sel T b H stop M) p x := by
    by_cases h : stop p x
    · exact .cut h
    exact make ⟨s.small p x run fail h,fail,h⟩
  refine ⟨?_,cut⟩
  by_cases h : inside sel H x
  · cases hit : success solve sel T M b p (project sel x) with
    | true => exact s.stable _ (s.eligible p x run h) hit
    | false => exact s.init p x h ((cut hit).weaken (fun _ _ ok => ok.1))
  exact s.outside p x run h

theorem all_covered (s : Stage solve sel T b H stop L M) (bin : Binary (system T))
    (run : Reach (system T) p x) : Account solve sel T b H stop M p x := by
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  clear run
  induction t with
  | start h =>
    apply account s (Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim) (.start h))
    exact fun keep => .start keep h
  | up _ ih => exact ih
  | one e t eq ih =>
    apply account s (Rank.sound (fun _ _ h => h.elim) (.one e t eq))
    exact fun keep => .one keep e (ih.2 (unary keep.2.1 e eq)) eq
  | two e t u eq l r =>
    apply account s (Rank.sound (fun _ _ h => h.elim) (.two e t u eq))
    intro keep
    have left := l.2 (pair keep.2.1 e r.1 eq)
    have right := r.2 (pair keep.2.1 e.symm l.1 (fun j => by have := eq j; omega))
    exact .two keep e left right eq

theorem failure_iff (s : Stage solve sel T b H stop L M) (bin : Binary (system T))
    (safe : ∀ p x, stop p x → Reach (system T) p x ∧ Fails solve sel T M b p x) :
    Reach (system T) p x ∧ Fails solve sel T M b p x ↔
      Cut (roots T) stop (retained solve sel T b H stop M) p x := by
  constructor
  · exact fun h => (all_covered s bin h.1).2 h.2
  · intro t
    refine ⟨t.sound (fun p x hx => (safe p x hx).1),?_⟩
    cases t with
    | cut h => exact (safe _ _ h).2
    | start h | one h | two h => exact h.2.1

end AckermannBVASS.Siblings
