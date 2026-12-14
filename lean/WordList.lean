import WordTrace
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

structure LB (A : Rep α) (W : World) (xs : W → List α) : Prop where
  len : NB W (fun x => (xs x).length)
  get : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat) (_hi : NB Y i)
    (l : ∀ y, i y < (xs (p y)).length) (R : Y → α → Prop),
    (∀ {Z : World} (q : Sub Z Y) (a : Z → α), (∀ z, a z = (xs (p (q z)))[i (q z)]'(l _)) →
      A Z a → PB Z (fun z => R (q z) (a z))) →
    PB Y (fun y => R y ((xs (p y))[i y]'(l y)))

theorem stable_list : Stable (LB A) := by
  intro W Y xs h p
  exact ⟨h.len.pull p,fun q => h.get (p.comp q)⟩

variable {F : W → Nat → Nat}
theorem trace_test (h : Parses C A) (u : BB W w) (g : AB W F) (t : NB W a) :
    PB W (fun x => Trace C (w x) (F x) (a x)) := by
  let idW : Sub W W := ⟨id,initial fun _ => Nat.le_refl _,fun r => r⟩
  apply PB.and ((u.drop (g idW t)).head false)
  apply t.all (R := fun x i => ∃ z, RowAt C (w x) (F x) i z)
  intro Y p i r
  have b := u.pull p
  have c := g p r
  have d := b.drop (g p r.succ)
  have y := h.2 (b.drop c.succ) (fun y _ tail => tail = (w (p y)).drop (F (p y) (i y+1))) (by
    intro Z q x tail e _ v
    apply (v.len.eq (d.len.pull q)).ext
    intro z
    obtain ⟨l,eq⟩ := h.1 _ _ _ (e z)
    constructor
    · intro len
      rw [eq,List.drop_drop]
      simp only [List.length_drop] at len l ⊢
      by_cases z0 : (tail z).length = 0
      · rw [List.drop_eq_nil_of_le (by omega),List.drop_eq_nil_of_le (by omega)]
      congr 1; omega
    exact fun a => congrArg List.length a)
  apply (((b.drop c).head true).and y).ext
  intro x; unfold RowAt; grind

theorem list_build (h : Parses C A) (u : BB W w) (g : AB W F)
    (t : NB W a) {xs : W → List α} (len : ∀ x, (xs x).length = a x)
    (row : ∀ x i (l : i < (xs x).length), RowAt C (w x) (F x) i (xs x)[i]) :
    LB A W xs := by
  refine ⟨by rw [funext len]; exact t,?_⟩
  intro Y p i r l R k
  apply (h.2 ((u.pull p).drop (g p r).succ) (fun y x _ => R y x) ?_).ext
  · intro y
    simp [(row _ _ (l y)).2]
  intro Z q x tail eq ha _
  apply k q x _ ha
  intro z
  have e := eq z
  rw [(row _ _ (l (q z))).2] at e
  exact (congrArg Prod.fst (Option.some.inj e)).symm

end AckermannBVASS.ClockTM
