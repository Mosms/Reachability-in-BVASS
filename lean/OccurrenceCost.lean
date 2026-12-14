import GuideCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable Batch
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

variable {g : Guide T}

structure OccSize (s : Nat) {X : Vec d → Prop} {c : CombinationColour X}
    {G : Rank.Grammar (Fin q) d} (o : Occurrence G p c) : Prop where
  before : wordMagnitude o.before ≤ s
  after : wordMagnitude o.after ≤ s
  fixed : ∀ i, (o.fixed i).natAbs ≤ s+s

theorem occurrence_size (ht : TableSize s T) (sz : GuideSize s g)
    (tags : Siblings.tableBound solve T s) {t : Letter D d q} (mem : t ∈ T)
    (c : CombinationColour (label t).atVec) :
    OccSize s (occurrence C solve g p mem c) := by
  obtain ⟨⟨cs,a,z⟩,F⟩ := t
  have u : ∀ i, (a i).natAbs ≤ s := ht.updates _ mem
  cases cs with
  | nil =>
    have e : Residue.side T z := by
      obtain ⟨v,l⟩ := (label_spec ..).mp c.base_mem
      let x := fun j => (addEffect a (intVec c.base) j).toNat
      exact C.side z x (.inr ⟨_,⟨a,_,_,List.mem_map.mpr ⟨_,mem,rfl⟩,v,rfl⟩,
        fun j => Int.toNat_of_nonneg (l rfl j)⟩)
    exact ⟨sz.path _ _,sz.path _ _,fun i => Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add (SideLayers.pair_size e (tags.2 z) i) (u i))⟩
  | cons i cs =>
    cases cs with
    | nil => exact ⟨sz.path _ _,sz.path _ _,fun j => Nat.le_trans (u j) (Nat.le_add_right ..)⟩
    | cons j rest =>
      have len : (i::j::rest).length ≤ 2 := C.bin _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
      obtain rfl : rest = [] := List.length_eq_zero_iff.mp (by simpa using len)
      exact ⟨sz.path _ _,sz.path _ _,fun k => Nat.le_trans (Int.natAbs_add_le ..)
        (Nat.add_le_add (u k) (by simpa [intVec] using Nat.le_trans (norm_covers _ k) (sz.tree j)))⟩

def siteWeight (s : Nat) := s+(s*(s+s)+s+s*(s+s))+s*s+(s+(s*(s+s+s)+s))

theorem deposit_size {X : Vec d → Prop} {c : CombinationColour X}
    {G : Rank.Grammar (Fin q) d} {o : Occurrence G p c}
    (h : OccSize s o) (ds : d ≤ s) (b : norm c.base ≤ s) :
    o.deposit.buffer ≤ siteWeight s ∧ ∀ i, (o.deposit.offset i).natAbs ≤ siteWeight s := by
  have f := Nat.le_trans (edge_upper _ h.fixed) (Nat.mul_le_mul_right _ ds)
  have a := h.before
  have z := h.after
  have w := Nat.le_trans (edge_upper (wordEffect o.before)
    (fun j => Nat.le_trans (wordEffect_abs_le _ j) a)) (Nat.mul_le_mul_right _ ds)
  constructor
  · change wordMagnitude o.before + (edgeMagnitude o.fixed + wordMagnitude o.after +
      edgeMagnitude o.fixed) + edgeMagnitude (wordEffect o.before) ≤ _
    unfold siteWeight; omega
  intro i
  have g := edge_upper (addEffect o.fixed (intVec c.base)) (M := s+s+s) (fun j =>
    Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (h.fixed j)
      (by simpa [intVec] using Nat.le_trans (norm_covers c.base j) b)))
  have e := Nat.le_trans g (Nat.mul_le_mul_right _ ds)
  apply Nat.le_trans (wordEffect_abs_le _ i)
  rw [wordMagnitude_append]
  change wordMagnitude o.before+(edgeMagnitude (addEffect o.fixed (intVec c.base)) +
    wordMagnitude o.after) ≤ _
  unfold siteWeight; omega
end AckermannBVASS.Joint.Effective.Geometric
