import WordRule
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {W V : World} {a b c i : W → Nat} {d : Nat}

open Encoding
variable {α β : Type} {A : Rep α} {xs : W → List α} {r : W → RawInstance}

theorem LB.every (h : LB A W xs) (R : W → α → Prop)
    (body : ∀ {Y : World} (p : Sub Y W) (a : Y → α), A Y a →
      PB Y (fun y => R (p y) (a y))) :
    PB W (fun x => ∀ a ∈ xs x, R x a) := by
  apply (h.each (fun x _ a => R x a) (fun p _ a _ m => body p a m)).ext
  intro x
  constructor
  · intro m a l
    obtain ⟨i,b,rfl⟩ := List.mem_iff_getElem.mp l
    exact m i b
  exact fun m _ _ => m _ (List.getElem_mem _)

theorem legal_test (d : Nat) (q : NB W a) {y : W → RawRule} (e : RuleB W y) :
    PB W (fun x => Legal d (a x) (y x)) :=
  (e.2.1.len.eq (NB.const d)).and ((e.2.2.lt q).and
    (e.1.every (fun x p => p < a x) (fun p _ b => b.lt (q.pull p))))

def Well (r : RawInstance) :=
  (∀ y ∈ r.2.2.1, Legal r.2.1 r.1 y) ∧ r.2.2.2.2.length = r.2.1 ∧ r.2.2.2.1 < r.1

def BoxRaw (B : Nat) (r : RawInstance) :=
  ∃ v < width r.2.1 B, (∀ i (l : i < r.2.2.2.2.length), digit (B+1) v i = r.2.2.2.2[i]) ∧
    ∀ t < 2^(r.1*width r.2.1 B), (∀ row ∈ r.2.2.1, RawClosed r.2.1 B t row) →
      marked (width r.2.1 B) t r.2.2.2.1 v

theorem well_test (d : Nat) (h : RawB W r) (dim : ∀ x, (r x).2.1 = d) :
    PB W (fun x => Well (r x)) := by
  unfold Well
  simp only [dim]
  exact (h.2.2.1.every (fun x y => Legal d (r x).1 y) (fun p _ e => legal_test d (h.1.pull p) e)).and
    ((h.2.2.2.2.len.eq (NB.const d)).and (h.2.2.2.1.lt h.1))

theorem box_test (d : Nat) (h : RawB W r) (dim : ∀ x, (r x).2.1 = d) (u : NB W a) :
    PB W (fun x => BoxRaw (a x) (r x)) := by
  unfold BoxRaw
  simp only [dim]
  have n := u.widthB d
  apply n.ex
  intro Y p v m
  apply PB.and
  · apply (stable_list h.2.2.2.2 p).each (fun y i z => digit (a (p y)+1) (v y) i = z)
    intro Z q j _ g f
    exact (((u.pull (p.comp q)).succ).digitB (m.pull q) g).eq f
  apply ((NB.const 2).pow ((h.1.mul n).pull p)).all
  intro Z q t k
  let j := p.comp q
  apply PB.imp _ ((n.pull j).mark k (h.2.2.2.1.pull j) (m.pull q))
  apply (stable_list h.2.2.1 j).every (fun z row => RawClosed d (a (j z)) (t z) row)
  intro U f _ e
  exact rawClosed_test d (u.pull (j.comp f)) (k.pull f) e

theorem rows_ok {xs : List α} {f : α → Option β} :
    (∃ ys, xs.mapM f = some ys) ↔ ∀ x ∈ xs, ∃ y, f x = some y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases e : f x <;> cases g : xs.mapM f <;>
      simp [List.mapM_cons,e,g] at ih ⊢ <;> grind

theorem rows_all {xs : List α} {ys : List β} {f : α → Option β}
    (h : xs.mapM f = some ys) (P : α → Prop) (Q : β → Prop)
    (e : ∀ x y, f x = some y → (P x ↔ Q y)) :
    (∀ x ∈ xs, P x) ↔ ∀ y ∈ ys, Q y := by
  induction xs generalizing ys with
  | nil => simp at h; subst ys; simp
  | cons x xs ih =>
    cases a : f x <;> cases b : xs.mapM f <;> simp [List.mapM_cons,a,b] at h
    subst ys
    simp only [List.forall_mem_cons,e _ _ a,ih b]

end AckermannBVASS.ClockTM
