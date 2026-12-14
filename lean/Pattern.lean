import GuardPrune

namespace AckermannBVASS.Patterns
open Reindex Siblings Rank Rows Marks Dimension

variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (s : Unary.Solver D d) (l : Lower D d r) (A : Output id T (need C s))

structure Pattern (p : Fin q) (R : Ray C s p) where
  height : Nat
  build : ∀ k, height ≤ k → ∀ Z : Fin q → Vec d → Prop,
    (∀ r x, Height.small (system T) k r x → Z r x) →
    (∀ r x, Z r x → Reach (system T) r x) →
    {E : List (Entry (grammar (system T) Z)) //
      ∀ h x (t : Run q d) u, t.root.1 = tag p true → t.Valid (Expand.plain T) →
      t.height ≤ R.depth → Batch.Layout (Marks.restricted (grammar (system T) Z) (h-1)) t u →
      Trace (Batch.blank d) (Batch.full u) (intVec x) → dominates x (add R.base R.step) →
      (∀ g ∈ DualBasis.rows H, Eliminate.dot g.val (intVec (add R.base R.step)) <
        Eliminate.dot g.val (intVec t.root.2)) → ∃ e ∈ E, e.fits p x t u}

abbrev Schedule := (p : Fin q) → (R : Ray C s p) → Pattern C s p R

def rays (sched : Schedule C s) : List (Σ p, Σ R, Pattern C s p R) :=
  (List.finRange q).flatMap fun p =>
    ((partition C s p A).val.filterMap Sum.getRight?).map fun R => ⟨p,R,sched p R⟩

def compileRays (sched : Schedule C s) : Catalogue T := by
  let jobs := rays C s A sched
  let K := (jobs.map fun a => a.2.2.height).sum
  let L := walls C s A
  have le (a) (ha : a ∈ jobs) : a.2.2.height ≤ K := summand (List.mem_map.mpr ⟨a,ha,rfl⟩)
  let get := fun a : {a // a ∈ jobs} => a.val.2.2.build K (le _ a.property)
    (Zone.freeAt s C l A L K) (fun _ _ h => (Batch.zone_spec ..).mpr (.inl h))
    (Zone.safe (Zone.stableZone s C l A L K))
  refine ⟨K,Zone.border s C l A L,Zone.safe (Zone.stableBorder s C l A L),jobs.attach.flatMap (fun a => (get a).val),?_⟩
  intro h p x run _ outside
  have stable := Zone.stableZone s C l A L K
  have reach := Rank.sound (Zone.safe stable) run
  have hit : Actual id T (need C s) p x :=
    Classical.byContradiction fun no => outside ((Zone.border_spec ..).mpr (.inl ⟨reach,no⟩))
  obtain ⟨z,hz,hx⟩ := (partition C s p A).property x reach hit
  cases z with
  | inl f =>
    have mem : f ∈ L := List.mem_flatMap.mpr
      ⟨p,List.mem_finRange _,List.mem_filterMap.mpr ⟨_,hz,rfl⟩⟩
    exact (outside ((Zone.border_spec ..).mpr (.inr
      ⟨f,mem,((Zone.extend s C l f).property p x hx).mpr reach⟩))).elim
  | inr R =>
    let job : Σ p, Σ R, Pattern C s p R := ⟨p,R,sched p R⟩
    have mem : job ∈ jobs := List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
      List.mem_map.mpr ⟨R,List.mem_filterMap.mpr ⟨_,hz,rfl⟩,rfl⟩⟩
    obtain ⟨t,u,rt,vt,ht,layout,tr,high⟩ := R.prune stable run hx
    obtain ⟨e,he,fit⟩ := (get ⟨job,mem⟩).property h x t u rt vt ht layout tr hx.1 high
    exact ⟨t,u,layout,tr,e,List.mem_flatMap.mpr ⟨⟨job,mem⟩,List.mem_attach ..,he⟩,fit⟩


abbrev Make (D : Nat) :=
  ∀ {d q r m} {T : Table D (d+1) q} {H : Fin m → Effect (d+1)},
  d+1 ≤ D → (s : Unary.Solver D (d+1)) → (C : Core T r H) → Schedule C s

def branches (gen : Generate D) (maker : Make D) : Branches D := by
  intro d le solve low r q T bin strong leaves cof pair rank lower
  let p := pick solve T pair
  let G := gen le solve T bin strong leaves cof p.val p.property
  let N := network solve strong p.val p.property (cof p.val) G.gen
  let C : Core T r G.H := ⟨bin,leaves,rank,N,G.tour,G.gen⟩
  let A := siblingSets solve low rank N C.tour bin G.gen leaves (positive N) lower
  let R := compileRays C solve lower A (maker le solve C)
  exact finish solve le T bin (Batch.split (Marks.interior R))


end AckermannBVASS.Patterns

namespace LinearBVASS
open AckermannBVASS

def patternPipeline (paths : Scheme.Nonzero d) (maker : Patterns.Make d) :=
  Dimension.pipeline paths (Patterns.branches (Inventory.generate paths) maker)

theorem pattern_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d) (maker : Patterns.Make d)
    (sim : Simulation (patternPipeline paths maker)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  reachability_bound_of_implementation hd sim.implementation

end LinearBVASS
