import PartitionBudget
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

theorem PatternSize.up {P : Pattern C solve p R} (h : PatternSize s P)
    (st : s ≤ t) : PatternSize t P := by
  refine ⟨Nat.le_trans h.height st,?_⟩
  intro k le Z small safe
  have e := h.entries k le Z small safe
  exact ⟨Nat.le_trans e.count st,fun a m =>
    ⟨Nat.le_trans (e.fields a m).1 st,Nat.le_trans (e.fields a m).2 st⟩⟩

theorem jobs_size (qs : q ≤ s) (parts : ∀ p, PartsSize C solve p A s)
    (pat : ∀ p (R : Ray C solve p), SmallRay s R → PatternSize t (sched p R)) :
    JobsSize (C := C) (solve := solve) (s*s+s+t) A sched := by
  have count : (List.finRange q).length ≤ s := by rw [List.length_finRange]; exact qs
  constructor
  · apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := s) (fun p =>
      Nat.le_trans (List.length_filterMap_le ..) (parts p).1))
    exact Nat.le_trans (Nat.mul_le_mul_right _ count) (by omega)
  · intro a m
    obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨z,h,e⟩ := List.mem_filterMap.mp m
    cases z with
    | inl y =>
      obtain rfl := Option.some.inj e
      have b : WallSize s y := (parts p).2 _ h
      exact ⟨Nat.le_trans b.1 (by omega),fun i => Nat.le_trans (b.2 i) (by omega)⟩
    | inr => contradiction
  · apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := s) ?_)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ count) (by omega)
    intro p
    rw [List.length_map]
    exact Nat.le_trans (List.length_filterMap_le ..) (parts p).1
  intro j m
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨R,g,rfl⟩ := List.mem_map.mp m
  obtain ⟨z,h,e⟩ := List.mem_filterMap.mp g
  cases z with
  | inl => contradiction
  | inr y =>
    obtain rfl := Option.some.inj e
    exact (pat p y ((parts p).2 _ h)).up (Nat.le_add_left ..)

def PatternBudget (P : Scheme.Nonzero D) (maker : Patterns.Make D) :=
  ∃ k, ∀ {s d q r} (le : d+1 ≤ D) {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Seeded T →
      let paths : Family.Paths D := Scheme.paths P
      let solve := Family.solver (d := d+1) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        ∀ p (R : Ray C solve p), SmallRay s R →
          PatternSize (budget (max 2 D) k s) (maker le solve C p R)



theorem jobs_budget {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    {maker : Patterns.Make D} (pat : PatternBudget P maker) : SeededJobs P maker := by
  obtain ⟨i,f⟩ := partition_budget h
  obtain ⟨j,g⟩ := pat
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,b⟩ := ((x.times x).plus x).plus x
  refine ⟨i+j+k,?_⟩
  intro s d q r le T strong o ht seeded paths solve bin live rank side cof G N C A ma
  let X := budget (max 2 D) i s
  let Y := budget (max 2 D) j X
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have parts := f strong o ht seeded bin live rank side cof A ma
  have use := jobs_size (Nat.le_trans ht.states sx) parts
    (g le strong o (ht.up sx) seeded bin live rank side cof A (ma.up sx))
  have lim : X*X+X+Y ≤ budget (max 2 D) (i+j+k) s := Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul xy xy) xy) (Nat.le_refl _))
    (Nat.le_trans (b Y) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (subsequent _ (Nat.le_refl _)))))
  refine ⟨Nat.le_trans use.wallCount lim,?_,Nat.le_trans use.rayCount lim,
    fun j m => (use.job j m).up lim⟩
  intro a m
  have t := use.wall a m
  exact ⟨Nat.le_trans t.1 lim,fun i => Nat.le_trans (t.2 i) lim⟩
end AckermannBVASS.Joint.Effective.Geometric
