import WallWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

structure PatternSize (s : Nat) (P : Pattern C solve p R) : Prop where
  height : P.height ≤ s
  entries : ∀ k le Z small safe, EntriesSize (T := T) s (P.build k le Z small safe).val

structure JobsSize (s : Nat) (A : Output id T (need C solve))
    (sched : Patterns.Schedule C solve) : Prop where
  wallCount : (walls C solve A).length ≤ s
  wall : ∀ a ∈ walls C solve A, WallSize s a
  rayCount : (Patterns.rays C solve A sched).length ≤ s
  job : ∀ j ∈ Patterns.rays C solve A sched, PatternSize s j.2.2

theorem built_size (low : Lower D d r) (h : JobsSize (C := C) (solve := solve) s A sched)
    (border : ∀ p, Width t (Zone.border solve C low A (walls C solve A) p)) :
    RaySize (s*s+s+t) (Patterns.compileRays C solve low A sched) := by
  let L := Patterns.rays C solve A sched
  let K := (L.map fun a => a.2.2.height).sum
  have cut : K ≤ s*s := Nat.le_trans (PlaneRank.sum_map L _ (n := s)
    (fun j m => (h.job j m).height)) (Nat.mul_le_mul_right _ h.rayCount)
  have le (a) (ha : a ∈ L) : a.2.2.height ≤ K := summand (List.mem_map.mpr ⟨a,ha,rfl⟩)
  let get := fun a : {a // a ∈ L} => a.val.2.2.build K (le _ a.property)
    (Zone.freeAt solve C low A (walls C solve A) K) (fun _ _ g => (Batch.zone_spec ..).mpr (.inl g))
    (Zone.safe (Zone.stableZone solve C low A (walls C solve A) K))
  have ok (a : {a // a ∈ L}) : EntriesSize (T := T) s (get a).val :=
    (h.job _ a.property).entries ..
  constructor
  · change K ≤ _; omega
  · intro z; exact (border z).up (Nat.le_add_left ..)
  change EntriesSize (T := T) _ (L.attach.flatMap (fun a => (get a).val))
  constructor
  · apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := s) (fun a => (ok a).count))
    rw [List.length_attach]
    exact Nat.le_trans (Nat.mul_le_mul_right _ h.rayCount) (by omega)
  intro e m
  obtain ⟨a,_,ea⟩ := List.mem_flatMap.mp m
  obtain ⟨u,v⟩ := (ok a).fields _ ea
  exact ⟨Nat.le_trans u (by omega),Nat.le_trans v (by omega)⟩

theorem border_size (low : Lower D d r) (h : JobsSize (C := C) (solve := solve) s A sched)
    (fail : ∀ p, Width s (A.failure p))
    (w : ∀ a, WallSize s a → ∀ p, Width t ((Zone.extend solve C low a).val p)) (p : Fin q) :
    Width (2+(s+t)) (Zone.border solve C low A (walls C solve A) p) := by
  unfold Zone.border
  apply Width.union [A.failure p,Relations.Form.union (walls C solve A) (fun a => (Zone.extend solve C low a).val p)] id (s := s+t)
  intro y mem
  rcases List.mem_cons.mp mem with rfl | m
  · exact (fail p).up (Nat.le_add_right ..)
  obtain rfl := List.mem_singleton.mp m
  exact (Width.union _ _ (fun a m => w a (h.wall a m) p)).up (Nat.add_le_add_right h.wallCount _)
end AckermannBVASS.Joint.Effective.Geometric
