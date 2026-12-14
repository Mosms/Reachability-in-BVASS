import WordSum
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {W V : World} {a b c i : W → Nat} {d : Nat}

open Encoding
variable {r : W → RawRule} {u : W → List Int} {v t : W → Nat}

def RawEq (d B v c n : Nat) (u : List Int) :=
  ∀ i (l : i < u.length), (digit (B+1) v i : Int) = u[i] + (total d B c i n : Int)

def RawClosed (d B t : Nat) (r : RawRule) :=
  ∀ v < width d B, ∀ c < (width d B)^r.1.length,
    (∀ i (h : i < r.1.length),
      marked (width d B) t r.1[i] (digit (width d B) c i)) →
    RawEq d B v c r.1.length r.2.1 → marked (width d B) t r.2.2 v

def Legal (d q : Nat) (r : RawRule) :=
  r.2.1.length = d ∧ r.2.2 < q ∧ ∀ p ∈ r.1, p < q

theorem legal_read {r : RawRule} :
    Legal d q r ↔ ∃ y, transition? q d r = some y := by
  unfold Legal transition?
  split <;> simp [*] <;> split <;> simp [*] <;> grind

theorem row_read {r : RawRule} {y : Transition Nat d} (h : transition? q d r = some y) :
    sane q y ∧ (RawClosed d B t' r ↔ ClosedRow B t' y) := by
  unfold transition? at h
  split at h
  · next l =>
      split at h
      · next m =>
          cases h
          refine ⟨m,?_⟩
          have eq (v c) : RawEq d B v c r.1.length r.2.1 ↔
              equation (fun j : Fin d => r.2.1[j.val]'(by rw [l]; exact j.isLt)) (zero d)
                (childrenVec d B c r.1.length) (unpack d B v) := by
            simp only [RawEq,equation,zero,Int.ofNat_zero,Int.add_zero,total_eq,unpack]
            exact ⟨fun a i => a _ _,fun a i e => a ⟨i,by omega⟩⟩
          simp only [RawClosed,ClosedRow,eq]
      contradiction
  contradiction

theorem stable_Z : Stable ZB := fun h p => ⟨h.1.pull p,h.2.pull p⟩
theorem stable_rule : Stable RuleB := stable_list.prod (stable_list.prod stable_nat)

theorem NB.mark (n : NB W a) (k : NB W t) (p : NB W b) (m : NB W v) :
    PB W (fun x => marked (a x) (t x) (b x) (v x)) :=
  (((NB.const 2).digitB k ((p.mul n).add m))).eq (NB.const 1)

theorem rawEq_test (d : Nat) (h : NB W a) (g : NB W v) (s : NB W c) (l : NB W b)
    (e : LB ZB W u) : PB W (fun x => RawEq d (a x) (v x) (c x) (b x) (u x)) := by
  apply e.each (fun x i z => (digit (a x+1) (v x) i : Int) = z + (total d (a x) (c x) i (b x) : Int))
  intro Y p j z r m
  have f := (h.pull p).succ.digitB (g.pull p) r
  have w := (h.pull p).sumB d (s.pull p) r (l.pull p)
  apply ((f.add m.2).eq (m.1.add w)).ext
  intro y; omega

theorem rawClosed_test (d : Nat) (h : NB W a) (g : NB W t) (e : RuleB W r) :
    PB W (fun x => RawClosed d (a x) (t x) (r x)) := by
  unfold RawClosed
  have n := h.widthB d
  apply n.all
  intro Y p v m
  apply ((n.pull p).pow (e.1.len.pull p)).all
  intro Z q c k
  let j := p.comp q
  have b := stable_rule e j
  have w := n.pull j
  have s := g.pull j
  apply PB.imp _ ((rawEq_test d (h.pull j) (m.pull q) k b.1.len b.2.1).imp
    (w.mark s b.2.2 (m.pull q)))
  apply b.1.each (fun y i z => marked (width d (a (j y))) (t (j y)) z
    (digit (width d (a (j y))) (c y) i))
  intro U f i z l d'
  exact (w.pull f).mark (s.pull f) d' ((w.pull f).digitB (k.pull f) l)

end AckermannBVASS.ClockTM

