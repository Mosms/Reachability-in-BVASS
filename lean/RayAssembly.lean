import RayCover

namespace AckermannBVASS.Dimension
open Siblings Rank Rows Marks

variable {T : Table D d q} {H : Fin m → Effect d}
  (C : Core T r H) (s : Unary.Solver D d) (l : Lower D d r) (A : Output id T (need C s))

structure Plan (p : Fin q) (R : Ray C s p) where
  height : Nat
  build : ∀ (L : List (Face H)) (k : Nat), height ≤ k →
    {E : List (Entry (grammar (system T) (free s C l A L k))) //
      ∀ h x, AtMost (grammar (system T) (free s C l A L k)) h p x →
        ¬ Height.small (system T) k p x → R.contains C s p x → represented E h p x}

abbrev Plans (D : Nat) :=
  ∀ {d q r m} {T : Table D (d+1) q} {H : Fin m → Effect (d+1)},
  d+1 ≤ D → (s : Unary.Solver D (d+1)) → (C : Core T r H) → (l : Lower D (d+1) r) →
  (A : Output id T (need C s)) → (p : Fin q) → (R : Ray C s p) → Plan C s l A p R

def walls := (List.finRange q).flatMap fun p =>
  (partition C s p A).val.filterMap Sum.getLeft?

abbrev Scheduled := (p : Fin q) → (R : Ray C s p) → Plan C s l A p R

def rays (sched : Scheduled C s l A) : List (Σ p, Σ R, Plan C s l A p R) :=
  (List.finRange q).flatMap fun p =>
    ((partition C s p A).val.filterMap Sum.getRight?).map fun R => ⟨p,R,sched p R⟩

def compileRays (sched : Scheduled C s l A) : Records s C l A := by
  let jobs := rays C s l A sched
  let K := (jobs.map fun a => a.2.2.height).sum
  let L := walls C s A
  have le (a) (ha : a ∈ jobs) : a.2.2.height ≤ K := summand (List.mem_map.mpr ⟨a,ha,rfl⟩)
  let get := fun a : {a // a ∈ jobs} => a.val.2.2.build L K (le _ a.property)
  refine ⟨L,K,jobs.attach.flatMap (fun a => (get a).val),?_⟩
  intro h p x run large hit high
  have reach := Rank.sound (free_sound s C l A L K) run
  obtain ⟨z,hz,hx⟩ := (partition C s p A).property x reach hit
  cases z with
  | inl f =>
    have mem : f ∈ L := List.mem_flatMap.mpr
      ⟨p,List.mem_finRange _,List.mem_filterMap.mpr ⟨_,hz,rfl⟩⟩
    exact (high f mem hx).elim
  | inr R =>
    let job : Σ p, Σ R, Plan C s l A p R := ⟨p,R,sched p R⟩
    have mem : job ∈ jobs := List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
      List.mem_map.mpr ⟨R,List.mem_filterMap.mpr ⟨_,hz,rfl⟩,rfl⟩⟩
    obtain ⟨t,u,layout,tr,e,he,fit⟩ := (get ⟨job,mem⟩).property h x run large hx
    exact ⟨t,u,layout,tr,e,List.mem_flatMap.mpr ⟨⟨job,mem⟩,List.mem_attach ..,he⟩,fit⟩

def fillRays (plans : Plans D) : Fill D :=
  fun le solve core lower out => compileRays core solve lower out (plans le solve core lower out)

end AckermannBVASS.Dimension

namespace LinearBVASS
open AckermannBVASS

theorem ray_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d) (plans : Dimension.Plans d)
    (sim : Simulation (generatedPipeline paths (Dimension.fillRays plans))) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  generated_bound_of_simulation hd paths (Dimension.fillRays plans) sim

end LinearBVASS
