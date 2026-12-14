import OccurrenceCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable Batch
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

variable {g : Guide T}

def siteBuffer (s : Nat) := siteWeight s+s*siteWeight s

structure SitesSize (s n : Nat) {U : Rank.Grammar (Fin q) d}
    (L : List (Site U p)) : Prop where
  period : (Batch.collect L).m ≤ (s+1)^n
  offset : ∀ j, ((Batch.collect L).offset j).natAbs ≤ n*siteWeight s
  buffer : (Batch.collect L).buffer ≤ n*siteBuffer s

theorem join_site {U : Rank.Grammar (Fin q) d} {L : List (Site U p)} (z : Site U p)
    (ds : d ≤ s) (h : SitesSize s n L) (m : z.colour.modulus ≤ s)
    (sz : OccSize s z.occurrence) (b : norm z.colour.base ≤ s) : SitesSize s (n+1) (z::L) := by
  obtain ⟨l,u⟩ := deposit_size sz ds b
  have e := Nat.le_trans (edge_upper _ u) (Nat.mul_le_mul_right _ ds)
  constructor
  · change z.colour.modulus * (Batch.collect L).m ≤ _
    rw [Nat.pow_succ,Nat.mul_comm]
    exact Nat.mul_le_mul h.period (Nat.le_succ_of_le m)
  · intro j
    change (z.occurrence.deposit.offset j + (Batch.collect L).offset j).natAbs ≤ _
    rw [Nat.succ_mul,Nat.add_comm (n*siteWeight s)]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (u j) (h.offset j))
  change z.occurrence.deposit.buffer+(Batch.collect L).buffer+
    edgeMagnitude z.occurrence.deposit.offset ≤ _
  have := h.buffer
  rw [Nat.succ_mul]
  unfold siteBuffer at *; omega

theorem sites_size (ht : TableSize s T) (sz : GuideSize s g) (tags : tableBound solve T s)
    {L : Word D d q} (sub : L ⊆ T) {c : TailColour (LabelWord.labels L).atVec}
    (f : Fields s c) : SitesSize s L.length (sites C solve g p sub c).val := by
  induction L with
  | nil =>
    exact ⟨Nat.le_refl _,fun _ => Nat.zero_le _,Nat.zero_le _⟩
  | cons t L ih =>
    rw [Executable.sites]
    dsimp only
    apply join_site _ ht.dim
    · apply ih
      apply Fields.mono
      exact f.project _
    · exact f.1
    · exact occurrence_size (C := C) ht sz tags _ _
    exact (f.project (Fin.castAdd (width L))).2.1

theorem visits_size (sz : GuideSize s g) (p : Fin q) (L : List (Fin q)) :
    wordMagnitude (PortVisit.connectorWord (g.visits p L)) ≤ L.length*(s+s) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons i L ih =>
    change wordMagnitude (((g.path p i).val ++ (g.path i p).val) ++
      PortVisit.connectorWord (g.visits p L)) ≤ _
    rw [wordMagnitude_append,wordMagnitude_append,List.length_cons,Nat.succ_mul]
    have := sz.path p i
    have := sz.path i p
    omega

theorem updates_size (ht : TableSize s T) {L : Word D d q} (sub : L ⊆ T)
    {x : Vec (width L)} (l : norm x ≤ s) :
    wordMagnitude (updates L x) ≤ L.length*(s*(s+s)) := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons t L ih =>
    have u := ht.updates t (sub List.mem_cons_self)
    have e := edge_upper (addEffect t.1.update (intVec (project (Fin.castAdd (width L)) x)))
      (M := s+s) (fun j => Nat.le_trans (Int.natAbs_add_le ..)
        (Nat.add_le_add (u j) (by simpa [intVec,project] using Nat.le_trans (norm_covers x (j.castAdd (width L))) l)))
    rw [updates,List.length_cons,Nat.succ_mul,Nat.add_comm (L.length*_)]
    exact Nat.add_le_add (Nat.le_trans e (Nat.mul_le_mul_right _ ht.dim))
      (ih (List.cons_subset.mp sub).2 (Nat.le_trans (norm_proj x _) l))
end AckermannBVASS.Joint.Effective.Geometric
