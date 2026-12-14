import WordNumber
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

open Classical
noncomputable def flag (P : Prop) : Word := if P then [0] else []
def PB (W : World) (P : W → Prop) := WB W (fun x => flag (P x))
variable {W V : World} {a b : W → Nat}
variable {P Q : W → Prop}

theorem PB.pull (h : PB W P) (p : Sub V W) : PB V (fun x => P (p x)) := p.lift h

theorem PB.ext (h : PB W P) (e : ∀ x, P x ↔ Q x) : PB W Q := by
  rw [← funext (fun x => propext (e x))]
  exact h

theorem PB.const (R : Prop) : PB W (fun _ => R) := Build.const _

theorem PB.branch {f g : W → Word} (h : PB W P) (u : WB W f) (v : WB W g) :
    WB W (fun x => if P x then f x else g x) := by
  apply (Build.ifTop Option.isSome h u v).ext
  intro x; by_cases e : P x <;> simp [flag,e]

theorem PB.choose (h : PB W P) (u : NB W a) (v : NB W b) :
    NB W (fun x => if P x then a x else b x) := by
  refine ⟨(u.small.plus v.small).smaller (by intro x; split <;> omega),?_⟩
  apply Build.ext (h.branch u.code v.code)
  intro x; split <;> rfl

theorem PB.neg (h : PB W P) : PB W (fun x => ¬ P x) := by
  apply Build.ext (h.branch (Build.const []) (Build.const [0]))
  intro x; by_cases e : P x <;> simp [flag,e]

theorem PB.and (h : PB W P) (g : PB W Q) : PB W (fun x => P x ∧ Q x) := by
  apply Build.ext (h.branch g (Build.const []))
  intro x; by_cases e : P x <;> simp [flag,e]

theorem PB.or (h : PB W P) (g : PB W Q) : PB W (fun x => P x ∨ Q x) := by
  apply Build.ext (h.branch (Build.const [0]) g)
  intro x; by_cases e : P x <;> simp [flag,e]

theorem PB.imp (h : PB W P) (g : PB W Q) : PB W (fun x => P x → Q x) :=
  (h.neg.or g).ext fun _ => by grind

theorem NB.zero (h : NB W a) : PB W (fun x => a x = 0) := by
  apply (Build.ifTop Option.isSome h.code (Build.const []) (Build.const [0])).ext
  intro x; cases e : a x <;> simp [e,unary,flag,List.replicate_succ]

theorem NB.le (h : NB W a) (g : NB W b) : PB W (fun x => a x ≤ b x) :=
  (h.sub g).zero.ext fun _ => Nat.sub_eq_zero_iff_le

theorem NB.lt (h : NB W a) (g : NB W b) : PB W (fun x => a x < b x) :=
  h.succ.le g

theorem NB.eq (h : NB W a) (g : NB W b) : PB W (fun x => a x = b x) :=
  ((h.le g).and (g.le h)).ext fun _ => by omega

end AckermannBVASS.ClockTM
