import WordQuant
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS

open Classical
variable {W V : World} {a b : W → Nat}
variable {P Q : W → Prop}

theorem NB.select (h : NB W a) (lim : ∀ x, b x ≤ a x)
    (body : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat), NB Y i →
      PB Y (fun y => b (p y) = i y)) : NB W b := by
  let f := fun x => unary (a x+1)
  let A := fun x i => if b x < i then b x else 0
  let v := fun x i => unary (A x i)
  let p := forget W f v
  let j := index (f := f)
  have cur : NB (inside W f v) (fun y => A (p y) (j y)) := by
    have e : Elementary (inside W f v).size (fun y => A (p y) (j y)) := by
      apply (h.pull p).small.smaller
      intro y; unfold A; split
      · exact lim _
      omega
    refine ⟨e, Build.var (G := localEnv W.env f v) (some none) ?_⟩
    change Elementary _ (fun y => (unary (A (p y) (j y))).length)
    simpa [unary] using e
  have t := h.succ.cursor v
  have go : Build (tickSize W.size) (localEnv W.env f v) (nextValue v) := by
    apply Build.ext ((body p j t).choose t cur).code
    intro y
    change unary (@ite Nat (b (p y) = j y) (propDecidable _) (j y) (A (p y) (j y))) = unary (A (p y) (j y+1))
    congr 1
    unfold A; repeat' first | omega | split
  have init : Build W.size W.env (fun x => v x 0) := by
    apply (Build.const []).ext; intro x; simp [v,A,unary]
  refine ⟨h.small.smaller lim, (Build.iterate h.succ.code init go).ext ?_⟩
  intro x; simp [v,A,unary,Nat.lt_succ_of_le (lim x)]

theorem NB.div (h : NB W a) (g : NB W b) : NB W (fun x => a x / b x) := by
  apply h.select (fun _ => Nat.div_le_self ..)
  intro Y p i t
  have u := h.pull p
  have v := g.pull p
  apply ((v.zero.and t.zero).or (v.zero.neg.and
    (((t.mul v).le u).and (u.lt (t.succ.mul v))))).ext
  intro y
  by_cases e : b (p y) = 0
  · simp [e,eq_comm]
  have pos := Nat.pos_of_ne_zero e
  simp only [e,false_and,not_false_eq_true,true_and,false_or]
  rw [← Nat.le_div_iff_mul_le pos, ← Nat.div_lt_iff_lt_mul pos]
  omega

theorem NB.mod (h : NB W a) (g : NB W b) : NB W (fun x => a x % b x) := by
  simpa only [← Nat.mod_eq_sub_div_mul] using h.sub ((h.div g).mul g)

end AckermannBVASS.ClockTM
