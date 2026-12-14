import WordDigits
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

theorem PB.iff (h : PB W P) (g : PB W Q) : PB W (fun x => P x ↔ Q x) :=
  ((h.imp g).and (g.imp h)).ext fun _ => by grind

theorem LB.each {xs : W → List α} (h : LB A W xs) (R : W → Nat → α → Prop)
    (body : ∀ {Y : World} (p : Sub Y W) (i : Y → Nat) (a : Y → α), NB Y i →
      A Y a → PB Y (fun y => R (p y) (i y) (a y))) :
    PB W (fun x => ∀ i (l : i < (xs x).length), R x i (xs x)[i]) := by
  let S := fun x i => ∀ l : i < (xs x).length, R x i (xs x)[i]
  apply (h.len.all (R := S) ?_).ext
  · intro x; unfold S; grind
  intro Y p i r
  apply ((r.lt (h.len.pull p)).guard (Q := fun y => ¬ S (p y) (i y)) ?_).neg.ext
  · intro y; unfold S; grind
  intro Z q l
  apply (h.get (p.comp q) _ (r.pull q) l (fun z a => R (p (q z)) (i (q z)) a)
    (fun j a _ ha => body ((p.comp q).comp j) _ a ((r.pull q).pull j) ha)).neg.ext
  intro z
  simp [S,Sub.comp,l z]

theorem digits_nb (h : LB BoolB W w) : NB W (fun x => number (w x)) := by
  apply ((NB.const 2).pow h.len).select
  · intro x
    have t := ((num_bits (w x) _).mp rfl).1
    exact Nat.le_of_lt ((Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)).mp t)
  intro Y p i u
  have b := stable_list h p
  apply (((u.div ((NB.const 2).pow b.len)).zero).and
    (b.each (fun y j v => bitAt (i y) j ↔ v = true) ?_)).ext
  · intro y; exact (num_bits _ _).symm.trans eq_comm
  intro Z q j v r t
  exact ((((u.pull q).div ((NB.const 2).pow r)).mod (NB.const 2)).eq (NB.const 1)).iff t

theorem nat_parser : Parses natCode NB := by
  have h := bool_parser.rows
  have eq (s : Bits) : natCode.read s = ((listCode boolCode).read s).map
      (fun z => (number z.1,z.2)) := read_number _ _ (Nat.le_refl _)
  constructor
  · intro s a r t
    rw [eq] at t
    obtain ⟨⟨l,b⟩,e,f⟩ := Option.map_eq_some_iff.mp t
    cases f; exact h.1 _ _ _ e
  intro W w u R k
  apply (h.2 u (fun x l t => R x (number l) t) ?_).ext
  · intro x
    rw [eq]
    cases (listCode boolCode).read (w x) with
    | none => simp
    | some z => cases z; simp; grind
  intro Y p l t e a r
  exact k p _ _ (fun y => by rw [eq,e y]; rfl) (digits_nb a) r

end AckermannBVASS.ClockTM
