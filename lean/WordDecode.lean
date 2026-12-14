import WordNatRead
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open TuringInput
variable {W V : World} {w : W → Bits} {a : W → Nat}
variable {α β : Type} {C : Codec α} {D : Codec β} {A : Rep α} {B : Rep β}
variable {s : Bits} {f : Nat → Nat} {n fuel : Nat}

open Encoding

def ZB : Rep Int := fun W f => NB W (fun x => (f x).toNat) ∧ NB W (fun x => (-f x).toNat)
def RuleB := product (LB NB) (product (LB ZB) NB)
def RawB := product NB (product NB (product (LB RuleB) (product NB (LB NB))))

theorem stable_nat : Stable NB := fun h p => h.pull p

theorem NB.ext {b : W → Nat} (h : NB W a) (e : ∀ x, a x = b x) : NB W b := funext e ▸ h

theorem int_parser : Parses intCode ZB := by
  have h := bool_parser.prod nat_parser (fun h p => PB.pull h p)
  let sign := fun z : Bool × Nat => if z.1 then Int.negSucc z.2 else Int.ofNat z.2
  have eq (s : Bits) : intCode.read s = ((pairCode boolCode natCode).read s).map
      (fun z => (sign z.1,z.2)) := by
    cases s with
    | nil => rfl
    | cons a s =>
      simp [intCode,pairCode,boolCode,natCode]
      cases readNat s <;> simp [sign]
  constructor
  · intro s a r t
    rw [eq] at t
    obtain ⟨⟨l,b⟩,e,f⟩ := Option.map_eq_some_iff.mp t
    cases f; exact h.1 _ _ _ e
  intro W w u R k
  apply (h.2 u (fun x l t => R x (sign l) t) ?_).ext
  · intro x
    rw [eq]
    cases (pairCode boolCode natCode).read (w x) with
    | none => simp
    | some z => cases z; simp; grind
  intro Y p l t e a r
  apply k p (fun y => sign (l y)) t (fun y => by rw [eq,e y]; rfl) _ r
  have b : PB Y (fun y => (l y).1 = true) := a.1
  constructor
  · have m := b.choose (NB.const 0) a.2
    apply m.ext; intro y; unfold sign; split <;> simp [*]
  · have m := b.choose a.2.succ (NB.const 0)
    apply m.ext; intro y; unfold sign; split <;> simp [*]

theorem raw_parser : Parses codec RawB :=
  nat_parser.prod (nat_parser.prod
    (((nat_parser.rows.prod (int_parser.rows.prod nat_parser stable_list) stable_list).rows).prod
      (nat_parser.prod nat_parser.rows stable_nat) stable_list) stable_nat) stable_nat

theorem decode_test (h : BB W w) (R : W → RawInstance → Prop)
    (body : ∀ {Y : World} (p : Sub Y W) (r : Y → RawInstance),
      (∀ y, decode (w (p y)) = some (r y)) → RawB Y r → PB Y (fun y => R (p y) (r y))) :
    PB W (fun x => ∃ r, decode (w x) = some r ∧ R x r) := by
  apply (raw_parser.2 h (fun x r t => t.length = 0 ∧ R x r) ?_).ext
  · intro x
    unfold decode
    cases codec.read (w x) with
    | none => simp
    | some z =>
      obtain ⟨a,b⟩ := z
      cases b <;> simp <;> grind
  intro Y p r t e a u
  apply u.len.zero.guard
  intro Z q l
  apply body (p.comp q) _ _ ((stable_nat.prod (stable_nat.prod (stable_list.prod
    (stable_nat.prod stable_list)))) a q)
  intro z
  have f : t (q z) = [] := List.length_eq_zero_iff.mp (l z)
  simp [decode,Sub.comp,e,f]

end AckermannBVASS.ClockTM
