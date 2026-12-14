import ResidueWitness
namespace AckermannBVASS.Dimension
open Rows Rank Residue

def parallel (x y : Effect d) := ∀ i j, x j * y i = x i * y j

theorem from_span (s : Span L x) (h : ∀ a ∈ L, parallel a y) : parallel x y := by
  induction s with
  | zero => intro i j; simp
  | unit mem => exact h _ mem
  | add _ _ ih jh =>
    intro i j; simp only [addEffect,Int.add_mul,ih i j,jh i j]
  | mul k _ ih =>
    intro i j; simp only [scale,Int.mul_assoc,ih i j]

theorem flip (h : parallel x y) : parallel y x := by
  intro i j
  rw [Int.mul_comm,Int.mul_comm (y i),h i j]

theorem unscale (h : parallel (scale k x) y) (ne : k ≠ 0) : parallel x y := by
  intro i j
  have e := h i j
  simp only [scale,Int.mul_assoc] at e
  have f : k * (x j * y i - x i * y j) = 0 := by rw [Int.mul_sub,e,Int.sub_self]
  have := (Int.mul_eq_zero.mp f).resolve_left ne
  omega

variable {T : Table D d q}
theorem common_line (rank : Bound T 1) (u : EffectWalk (Tail.edge T) p p w)
    (v : EffectWalk (Tail.edge T) r r t) : parallel (wordEffect w) (wordEffect t) := by
  obtain ⟨L,len,g⟩ := rank
  obtain ⟨k,ne,s⟩ := g _ _ u
  obtain ⟨m,nz,b⟩ := g _ _ v
  apply unscale _ ne
  apply from_span s
  intro a ha
  apply flip
  apply unscale _ nz
  apply from_span b
  intro c hc
  have e : c = a := by
    match L with
    | [] => contradiction
    | [_] => simp at ha hc; exact hc.trans ha.symm
    | _::_::_ => simp at len
  subst c
  exact fun i j => Int.mul_comm ..

theorem side_line (rank : Bound T 1) (strong : Strong T) (s : side T p)
    (u : EffectWalk (Tail.edge T) p p w) (e : wordEffect w = intVec c)
    (hx : Reach (system T) p x) (hy : Reach (system T) p y) (i : Fin d) :
    OnLine x y c i := by
  obtain ⟨l,r,a,h⟩ := s
  obtain ⟨t,ret⟩ := strong r l
  intro j
  have aux (z) (hz : Reach (system T) p z) :
      (a j + (z j : Int) + wordEffect t j) * (c i : Int) =
      (a i + (z i : Int) + wordEffect t i) * (c j : Int) := by
    have edge : Tail.edge T l r (addEffect a (intVec z)) :=
      .inr ⟨p,a,z,h,.start (.inl hz),rfl⟩
    have g := common_line rank (.cons edge ret) u i j
    rw [wordEffect_cons,e] at g
    exact g
  have a₁ := aux x hx
  have a₂ := aux y hy
  apply Int.ofNat_inj.mp
  simp only [Int.add_mul,Int.natCast_add,Int.natCast_mul] at a₁ a₂ ⊢
  omega
end AckermannBVASS.Dimension
