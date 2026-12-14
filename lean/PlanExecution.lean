import Oriented
namespace AckermannBVASS.Joint.PlaneRank
open Scheme
open Planar.Paths.Cone (signed)
variable {V : OrdinaryVASS d} {p q : Fin V.states} {s : Fin d → Bool}

def Real (V : OrdinaryVASS d) (p q : Fin V.states) (x y : Effect d) (m : Nat) :=
  ∃ bs, legal V p q bs = true ∧ bs.length ≤ m ∧
    (∀ b ∈ bs, b.word.length ≤ m) ∧ Realizes bs x y

theorem Plan.real (plan : Plan V s p q w m) (endpt : y = addEffect x (wordEffect w))
    (pay : Funded s x y (m*UnaryPrune.W V)) : Real V p q x y m := by
  induction plan generalizing x with
  | nil =>
    have e : y = x := by funext j; simpa [addEffect,wordEffect] using congrFun endpt j
    rw [e]
    exact ⟨[],by simp [legal],Nat.le_refl _,by simp,.nil⟩
  | @cons u w m p q r k h ok t ih =>
    let z := Scheme.advance x u (k+1)
    have first : z = addEffect x (wordEffect (copies u (k+1))) := (word_copies ..).symm
    have last : y = addEffect z (wordEffect w) := by
      rw [endpt,wordEffect_append,first]
      funext j; simp [addEffect,Int.add_assoc]
    have bounds (j : Fin d) :
        ((wordMagnitude u : Int) ≤ if s j then x j else z j) ∧
        ((m*UnaryPrune.W V : Nat) : Int) ≤ if s j then z j else y j := by
      have debit := pay j
      rw [Nat.add_mul,Nat.succ_mul] at debit
      have a := signed_block h ok j
      have b := t.net j
      have c := congrFun first j
      have e := congrFun last j
      have f := mass_le h
      cases g : s j <;> simp only [signed,g,Bool.false_eq_true,↓reduceIte,addEffect] at debit a b c e ⊢ <;> omega
    have run := paid_block (V := V) ok (x := x) (fun j => (bounds j).1)
    obtain ⟨bs,leg,len,sz,real⟩ := ih last (fun j => (bounds j).2)
    let b : Block d := ⟨u,decide (p = r)⟩
    refine ⟨b::bs,(legal_cons ..).mpr ⟨r,h,by simp [b]; exact Classical.em _ |>.symm,leg⟩,
      by simp; omega,?_,.cons ?_ run real⟩
    · intro c mem
      rcases List.mem_cons.mp mem with rfl|g
      · change u.length ≤ _; omega
      have := sz c g; omega
    rcases ok with rfl|⟨e,_⟩
    · exact .inr rfl
    exact .inl (decide_eq_true e)

theorem Real.up (h : Real V p q x y m) (le : m ≤ n) : Real V p q x y n := by
  obtain ⟨bs,ok,len,sz,r⟩ := h
  exact ⟨bs,ok,Nat.le_trans len le,fun _ g => Nat.le_trans (sz _ g) le,r⟩
end AckermannBVASS.Joint.PlaneRank
