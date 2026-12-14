import WordLogic
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

variable {W V : World} {a b : W → Nat}
variable {P Q : W → Prop}

theorem NB.cursor (h : NB W a) (v : W → Nat → Word) :
    NB (inside W (fun x => unary (a x)) v) (index (f := fun x => unary (a x))) := by
  let f := fun x => unary (a x)
  let p := forget W f v
  have ha := h.pull p
  have rem : NB (inside W f v) (fun y => a (p y)-index (f := f) y) := by
    refine ⟨ha.small.smaller fun _ => Nat.sub_le ..,?_⟩
    have e (y : Tick f) : localEnv W.env f v none y = unary (a (p y)-index (f := f) y) := by
      change (unary (a (p y))).drop (index (f := f) y) = _
      simp [unary]
    apply Build.ext _ e
    apply Build.var (G := localEnv W.env f v) none
    apply ha.small.smaller
    intro y
    exact Nat.le_trans (Nat.le_of_eq (congrArg List.length (e y))) (by simp [unary])
  have eq : (fun y => a (p y) - (a (p y)-index (f := f) y)) = index (f := f) := by
    funext y
    have t : index (f := f) y < a (p y) := by
      simpa [f,unary] using (show index (f := f) y < (f (p y)).length from y.property)
    omega
  rw [← eq]; exact ha.sub rem

theorem NB.ex (h : NB W a) {R : W → Nat → Prop}
    (body : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat), NB Y i →
      PB Y (fun y => R (p y) (i y))) : PB W (fun x => ∃ i < a x, R x i) := by
  let f := fun x => unary (a x)
  let A := fun x n => ∃ i < n, R x i
  let v := fun x i => flag (A x i)
  let p := forget W f v
  have cur : PB (inside W f v) (fun y => A (p y) (index (f := f) y)) := by
    apply Build.var (G := localEnv W.env f v) (some none)
    apply (LinearBVASS.fixed 1).smaller
    intro y
    change (flag _).length ≤ 1
    unfold flag; split <;> decide
  have step := cur.or (body p (index (f := f)) (h.cursor v))
  have go : Build (tickSize W.size) (localEnv W.env f v) (nextValue v) := by
    apply PB.ext (Q := fun y => A (p y) (index (f := f) y+1)) step
    intro y
    unfold A
    constructor
    · rintro (⟨i,l,r⟩|r)
      · exact ⟨i,by omega,r⟩
      exact ⟨_,Nat.lt_succ_self _,r⟩
    rintro ⟨i,l,r⟩
    by_cases e : i = index (f := f) y
    · exact .inr (e ▸ r)
    exact .inl ⟨i,by omega,r⟩
  have init : Build W.size W.env (fun x => v x 0) := by
    apply (Build.const []).ext; intro x; simp [v,A,flag]
  apply (Build.iterate h.code init go).ext
  intro x; simp [v,A,unary]

theorem NB.all (h : NB W a) {R : W → Nat → Prop}
    (body : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat), NB Y i →
      PB Y (fun y => R (p y) (i y))) : PB W (fun x => ∀ i < a x, R x i) := by
  apply (h.ex (R := fun x i => ¬ R x i) (fun p i hi => (body p i hi).neg)).neg.ext
  intro x; simp

end AckermannBVASS.ClockTM
