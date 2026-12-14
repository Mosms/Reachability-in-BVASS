import Compile

namespace AckermannBVASS.Rank
open Trees Relations

variable {G : Grammar Q d}

/-- A witness may carry a colour only at certain ranks. -/
structure Ranked (G : Grammar Q d) where
  state : Q
  base : Vec d
  modulus : Nat
  large : 2 ≤ modulus
  valid : AtMost G 0 state base
  witness : Nat → Vec d → Prop
  lower : ∀ k y, witness k y → dominates y base
  combine : ∀ h (ys : List (Vec d)), 1 ≤ h → ys.length = modulus →
    (∀ y ∈ ys, ∃ k ≤ h, witness k y) → AtMost G h state (aggregate base ys)

def Ranked.select (c : Ranked G) : Colour (G := G) where
  state := c.state
  base := c.base
  modulus := c.modulus
  large := c.large
  valid := c.valid
  member y := ∃ k, c.witness k y ∧ ∀ j, AtMost G j c.state y → k ≤ j
  dominates y h := by obtain ⟨k,h,_⟩ := h; exact c.lower k y h
  batch h ys pos len all := c.combine h ys pos len (by
    intro y hy
    obtain ⟨⟨k,hw,low⟩,t⟩ := all y hy
    exact ⟨k,low h t,hw⟩)

theorem minimal_rank (t : AtMost G h p x) :
    ∃ k, AtMost G k p x ∧ ∀ j, AtMost G j p x → k ≤ j := by
  classical
  induction h using Nat.strongRecOn with
  | ind h ih =>
    by_cases lo : ∃ j < h, AtMost G j p x
    · obtain ⟨j,hj,run⟩ := lo
      exact ih j hj run
    exact ⟨h,t,fun j run => Nat.le_of_not_gt fun lt => lo ⟨j,lt,run⟩⟩

theorem ranked_cover (C : Fin m → Ranked G)
    (all : ∀ h p x, AtMost G h p x → ∃ i, (C i).state = p ∧ (C i).witness h x) :
    Covers (fun i => (C i).select) := by
  intro h p x t
  obtain ⟨k,hk,low⟩ := minimal_rank t
  obtain ⟨i,rfl,mem⟩ := all k p x hk
  exact ⟨i,rfl,k,mem,low⟩

def freeColour (S : System Q d) (Z : Q → Vec d → Prop) (p : Q)
    (c : CombinationColour (Z p)) : Colour (G := grammar S Z) where
  state := p
  base := c.base
  modulus := c.modulus * 2
  large := by have := c.modulus_pos; omega
  valid := .start (.inl c.base_mem)
  member := c.member
  dominates := c.dominates_base
  batch h ys _ len all := by
    have pos := c.modulus_pos
    have ok := c.combination ys (fun y hy => (all y hy).1) (by omega)
      (by rw [len]; exact Nat.dvd_mul_right ..)
    exact (AtMost.start (G := grammar S Z) (p := p) (.inl ok)).weaken (Nat.zero_le h)

def freeList (solve : Unary.Solver D d) (S : System (Fin q) d) (A : Sets D d q) :=
  (List.finRange q).flatMap fun p =>
    (solve (A p)).colours.map (freeColour S (fun u => (A u).atVec) p)

def mix (solve : Unary.Solver D d) (S : System (Fin q) d) (A : Sets D d q)
    (extra : List (Ranked (grammar S (fun u => (A u).atVec)))) :=
  freeList solve S A ++ extra.map Ranked.select

def outside (S : System (Fin q) d) (A : Sets D d q)
    (extra : List (Ranked (grammar S (fun u => (A u).atVec)))) :=
  ∀ h p x, AtMost (grammar S (fun u => (A u).atVec)) h p x → ¬ (A p).atVec x →
    ∃ c ∈ extra, c.state = p ∧ c.witness h x

theorem mix_cover (solve : Unary.Solver D d) (S : System (Fin q) d) (A : Sets D d q)
    (extra : List (Ranked (grammar S (fun u => (A u).atVec))))
    (cover : outside S A extra) : Covers (mix solve S A extra).get := by
  classical
  intro h p x t
  by_cases yes : (A p).atVec x
  · obtain ⟨c,mem,hx⟩ := (solve (A p)).covers x yes
    have inList : freeColour S (fun u => (A u).atVec) p c ∈ mix solve S A extra :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
        List.mem_map.mpr ⟨c,mem,rfl⟩⟩)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp inList
    exact ⟨i,by rw [hi]; rfl,by rw [hi]; exact hx⟩
  · obtain ⟨k,hk,low⟩ := minimal_rank t
    obtain ⟨c,mem,rfl,hx⟩ := cover k p x hk yes
    have inList : c.select ∈ mix solve S A extra :=
      List.mem_append_right _ (List.mem_map.mpr ⟨c,mem,rfl⟩)
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp inList
    exact ⟨i,by rw [hi]; rfl,by rw [hi]; exact ⟨k,hx,low⟩⟩

end AckermannBVASS.Rank
