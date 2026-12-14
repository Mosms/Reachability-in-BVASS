import SubdivideCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

variable {solve : Unary.Solver D d} {C : Dimension.Core T r H}
  {L₀ : LinearChart d}

def partTotal (s u : Nat) :=
  s+s*splitCount s u^(s+1)+partSize s u (envelope s u)

theorem part_elementary : Elementary id (fun s => partTotal s s) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => envelope s s) := by unfold envelope driftRate; elem_nat
  unfold partTotal splitCount partSize
  elem_nat

theorem part_total (a : s ≤ t) (b : u ≤ t) : partTotal s u ≤ partTotal t t := by
  have l : envelope s u ≤ envelope t t := by
    unfold envelope
    apply Nat.mul_le_mul _ (Nat.succ_le_succ a)
    apply Nat.le_trans (Nat.pow_le_pow_left (show driftRate s u ≤ driftRate t t by
      unfold driftRate; width_mono) _)
    exact Nat.pow_le_pow_right (by unfold driftRate; omega) a
  have v : splitCount s u ≤ splitCount t t := by unfold splitCount; width_mono
  have r := Nat.le_trans (Nat.pow_le_pow_left v (s+1))
    (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ a))
  unfold partTotal partSize
  width_mono

theorem part_up {z : Part C solve p} (g : PartBound (C := C) (solve := solve) (p := p) s z)
    (st : s ≤ t) : PartBound (C := C) (solve := solve) (p := p) t z := by
  cases z with
  | inl f =>
    change WallSize s f at g
    exact ⟨Nat.le_trans g.1 st,fun j => Nat.le_trans (g.2 j) st⟩
  | inr R =>
    change SmallRay s R at g
    exact ⟨Nat.le_trans g.base st,Nat.le_trans g.step st,small_up g.run st⟩

def PartsSize (C : Dimension.Core T r H) (solve : Unary.Solver D d) (p : Fin q)
    (A : Output id T (need C solve)) (s : Nat) :=
  (Dimension.partition C solve p A).val.length ≤ s ∧
    ∀ z ∈ (Dimension.partition C solve p A).val,
      PartBound (C := C) (solve := solve) (p := p) s z

theorem parts_size (dim : d ≤ s) (dual : DualSize s H)
    (start : StartBound s u C solve p) {A : Output id T (need C solve)}
    (size : ChartsSize s (Charts.pieces H (C.net.base p) solve A p)) :
    PartsSize C solve p A (partTotal s u) := by
  let L := Charts.pieces H (C.net.base p) solve A p
  have fits (U) (mem : U ∈ L) : Dimension.Fits C solve p U :=
    fun _ hx => (Charts.pieces_spec ..).mp ⟨U,mem,hx⟩
  let f := fun a : {U // U ∈ L} => (subdivide a.val (fits _ a.property)).val
  have sub (a : {U // U ∈ L}) := subdivisions dim dual start (fits _ a.property)
    s 0 (size.chart _ a.property).1 (by omega)
    (fun y m => norm_upper _ ((size.chart _ a.property).2.2 y m))
    (by rw [Nat.pow_zero,Nat.one_mul]; exact Nat.succ_le_succ (norm_upper _ (size.chart _ a.property).2.1))
  constructor
  · have l := PlaneRank.flat_bound L.attach f (n := splitCount s u ^ (s+1)) (fun a => (sub a).1)
    rw [List.length_attach] at l
    unfold Dimension.partition
    dsimp only
    rw [List.length_append,List.length_map]
    exact Nat.le_trans (Nat.add_le_add dual.len (Nat.le_trans l (Nat.mul_le_mul_right _ size.count)))
      (Nat.le_add_right ..)
  intro z m
  rcases List.mem_append.mp m with m | m
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.zero_le _,fun j => Nat.le_trans (dual.row g h j) (by unfold partTotal; omega)⟩
  obtain ⟨a,_,e⟩ := List.mem_flatMap.mp m
  exact part_up ((sub a).2 z e) (Nat.le_add_left ..)
end AckermannBVASS.Joint.Effective.Geometric
