import WordList
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

def GoodRows (C : Codec α) (s : Bits) (R : List α → Bits → Prop) (n : Nat) (f : Nat → Nat) :=
  (f 0 = 0 ∧ Trace C s f n ∧ n ≤ s.length) ∧
    ∃ xs, readRows C s.length s = some (xs,s.drop (f n+1)) ∧ R xs (s.drop (f n+1))

theorem good_ext {R : List α → Bits → Prop} (e : same (n+1) f g) :
    GoodRows C s R n f → GoodRows C s R n g := by
  rintro ⟨⟨a,⟨b,c⟩,d⟩,t⟩
  have endp := e n (by omega)
  refine ⟨⟨(e 0 (by omega)).symm.trans a,⟨by rw [← endp]; exact b,?_⟩,d⟩,by rw [← endp]; exact t⟩
  intro i l
  unfold RowAt
  rw [← e i (by omega),← e (i+1) (by omega)]
  exact c i l

theorem Parses.rows (h : Parses C A) : Parses (listCode C) (LB A) := by
  constructor
  · intro s xs t e
    obtain ⟨f,_,u,v,_,_⟩ := trace_complete (s := s) (b := 0) (fuel := s.length)
      (xs := xs) (t := t) h (Nat.zero_le _) (by rw [List.drop_zero]; exact e)
    have l : f xs.length < s.length := by
      apply Nat.lt_of_not_ge; intro z
      have b := u.1
      rw [List.drop_eq_nil_of_le z] at b
      contradiction
    rw [v,List.length_drop]
    exact ⟨by omega,by rw [show s.length - (s.length - (f xs.length+1)) = f xs.length+1 by omega]⟩
  intro W w u R k
  let H := fun x n => GoodRows C (w x) (R x) n
  apply (u.len.succ.ex (R := fun x n => ∃ f, (∀ i < n+1, f i ≤ (w x).length) ∧ H x n f) ?_).ext
  · intro x
    constructor
    · rintro ⟨n,_,f,_,_,xs,e,r⟩
      exact ⟨xs,_,e,r⟩
    rintro ⟨xs,t,e,r⟩
    obtain ⟨f,a,b,c,d,l⟩ := trace_complete (s := w x) (b := 0) (fuel := (w x).length)
      (xs := xs) (t := t) h (Nat.zero_le _) (by rw [List.drop_zero]; exact e)
    subst t
    exact ⟨_,Nat.lt_succ_of_le l,_,d,⟨a,b,l⟩,xs,e,r⟩
  intro Y p n hn
  have v := u.pull p
  apply hn.succ.arr v.len (R := fun y f => H (p y) (n y) f) (fun _ _ _ e => good_ext e)
  intro Z q F g
  have m := hn.pull q
  have r := v.pull q
  let idZ : Sub Z Z := ⟨id,initial fun _ => Nat.le_refl _,fun t => t⟩
  have test := (g idZ (NB.const 0)).zero.and ((trace_test h r g m).and (m.le r.len))
  unfold H GoodRows
  apply test.guard
  intro U j ok
  have run (y : U) := trace_sound (ok y).2.1 (ok y).2.2
  simp only [(show ∀ y, F (j y) 0 = 0 from fun y => (ok y).1),List.drop_zero] at run
  let xs := fun y => Classical.choose (run y)
  have spec (y) := Classical.choose_spec (run y)
  have list := list_build h (r.pull j) (g.pull j) (m.pull j) (xs := xs)
    (fun y => (spec y).2.1) (fun y => (spec y).2.2)
  have result := k ((p.comp q).comp j) xs _ (fun y => (spec y).1) list
    ((r.pull j).drop (g j (m.pull j)).succ)
  apply result.ext
  intro y
  constructor
  · exact fun z => ⟨xs y,(spec y).1,z⟩
  rintro ⟨a,e,d⟩
  have eq : xs y = a := congrArg Prod.fst (Option.some.inj ((spec y).1.symm.trans e))
  subst a
  exact d

end AckermannBVASS.ClockTM
