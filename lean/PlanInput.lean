import SitesCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable Batch
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

variable {g : Guide T}

def deposits (g : Guide T) (B : Bundle R) :=
  Batch.collect (Executable.sites C solve g p B.sub
    (B.colour.mono (Y := (LabelWord.labels B.word).atVec) (fun _ h => h.1))).val

def itinerary (g : Guide T) (B : Bundle R) :=
  PortVisit.connectorWord (g.visits p (B.word.map fun t => t.1.target))

def deficit (g : Guide T) (B : Bundle R) :=
  negEffect (addEffect (deposits g B).offset (wordEffect (itinerary g B)))

theorem deficit_lat (g : Guide T) (B : Bundle R) : InEffectLattice H (deficit g B) := by
  let cs := (Executable.sites C solve g p B.sub
    (B.colour.mono (Y := (LabelWord.labels B.word).atVec) (fun _ h => h.1))).val
  let ps := g.visits p (B.word.map fun t => t.1.target)
  have x := depositLat C (real T g.k) cs
  have y := C.net.cycles p _ (genuine (real T g.k) (PortVisit.connectorWord_closed ps))
  exact (x.add y).neg.to_signed

def siteTotal (s : Nat) :=
  (s+1)^s + s*(s*(s*(s+s))+(s+s)) + s*(s*siteWeight s+s*(s+s)) +
    s*siteBuffer s + s*(s+s) + s*(s*(s+s)) + s*(s*siteWeight s) + s

theorem site_elem : Elementary id siteTotal := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold siteTotal siteBuffer siteWeight; elem_nat

structure SiteLimit (s : Nat) (g : Guide T) (B : Bundle R) : Prop where
  period : (deposits g B).m ≤ s
  reserve : edgeMagnitude (LabelWord.reserve R B) ≤ s
  delta : edgeMagnitude (deficit g B) ≤ s
  buffer : (deposits g B).buffer ≤ s
  visits : wordMagnitude (itinerary g B) ≤ s
  weight : wordMagnitude (updates B.word B.colour.base) ≤ s
  offset : edgeMagnitude (deposits g B).offset ≤ s

theorem site_limit (ht : TableSize s T) (sz : GuideSize s g) (tags : tableBound solve T s)
    (small : SmallRay s R) {B : Bundle R} (bs : BundleSize s B) :
    SiteLimit (siteTotal s) g B := by
  have f := sites_size (C := C) (p := p) ht sz tags B.sub
    (bs.fields.mono (Y := (LabelWord.labels B.word).atVec) (fun _ h => h.1))
  have ds := ht.dim
  have l := bs.len
  have a : (deposits g B).m ≤ (s+1)^s := Nat.le_trans f.period
    (Nat.pow_le_pow_right (Nat.succ_pos _) l)
  have o (i) : ((deposits g B).offset i).natAbs ≤ s*siteWeight s :=
    Nat.le_trans (f.offset i) (Nat.mul_le_mul_right _ l)
  have t : (deposits g B).buffer ≤ s*siteBuffer s :=
    Nat.le_trans f.buffer (Nat.mul_le_mul_right _ l)
  have w := Nat.le_trans (updates_size ht B.sub bs.fields.2.1) (Nat.mul_le_mul_right _ l)
  have v : wordMagnitude (itinerary g B) ≤ s*(s+s) := by
    apply Nat.le_trans (visits_size sz _ _)
    rw [List.length_map]; exact Nat.mul_le_mul_right _ l
  have u := Nat.le_trans (edge_upper _ o) (Nat.mul_le_mul_right _ ds)
  have e : edgeMagnitude (deficit g B) ≤ s*(s*siteWeight s+s*(s+s)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply edge_upper
    intro j
    unfold deficit negEffect addEffect
    rw [Int.natAbs_neg]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (o j)
      (Nat.le_trans (wordEffect_abs_le _ _) v))
  have r : edgeMagnitude (LabelWord.reserve R B) ≤ s*(s*(s*(s+s))+(s+s)) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply edge_upper
    intro j
    unfold LabelWord.reserve Residue.diff addEffect negEffect
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Int.natAbs_neg]
    exact Nat.add_le_add (Nat.le_trans (wordEffect_abs_le _ _) w)
      (by simpa [intVec] using Nat.le_trans (norm_covers _ j) small.sum)
  constructor <;> unfold siteTotal <;> omega
end AckermannBVASS.Joint.Effective.Geometric
