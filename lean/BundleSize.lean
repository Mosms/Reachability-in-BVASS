import RayDepth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

structure BundleSize (s : Nat) (B : Bundle R) : Prop where
  len : B.word.length ≤ s
  fields : Fields s B.colour

theorem bundle_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m r} {T : Table D d q} {H : Fin m → Effect d}
      {C : Dimension.Core T r H} {solve : Unary.Solver D d} {p} {R : Ray C solve p},
      TableSize s T → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) →
      (∀ j, (C.net.base p j).natAbs ≤ s) → DualSize s H →
      norm (add R.base R.step) ≤ s → 2^R.depth ≤ s →
      let Y := budget (max 2 D) k s
      (bundles R paths).length ≤ Y ∧ ∀ B ∈ bundles R paths, BundleSize Y B := by
  obtain ⟨i,f⟩ := filter_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s : Nat => (s+1)^s*s) := by elem_nat
  obtain ⟨j,b⟩ := y
  refine ⟨i+j,?_⟩
  intro s d q m r T H C solve p R ht ms mag base dual sm depth Y
  let X := budget (max 2 D) i s
  let L := boundedWords T (2^R.depth)
  let G := fun u : {l // l ∈ L} =>
    (Family.formula paths (LabelWord.filter H (C.net.base p) (add R.base R.step) u.val)).rewriteTo
      (filter_spec H (C.net.base p) (add R.base R.step) _)
  have len (u : {l // l ∈ L}) : u.val.length ≤ s :=
    Nat.le_trans ((boundedWords_correct ..).mp u.property).1 depth
  have ok (u : {l // l ∈ L}) : Good X (G u) :=
    Good.rewrite _ (f ht ((boundedWords_correct ..).mp u.property).2 (len u) ms mag base dual sm)
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  constructor
  · have cnt : L.attach.length ≤ (X+1)^X := by
      rw [List.length_attach]
      exact Nat.le_trans (Flat.number_words ..) (Nat.le_trans
        (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.le_trans ht.rows sx)) _)
        (Nat.pow_le_pow_right (by omega) (Nat.le_trans depth sx)))
    apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := X) ?_)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ cnt) (Nat.le_trans (b X)
        (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
          (subsequent _ (Nat.le_refl X))))
    intro u; rw [List.length_map]; exact (ok u).1
  intro B mem
  obtain ⟨u,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  exact ⟨Nat.le_trans (len u) (Nat.le_trans sx xy),((ok u).2 c mc).up xy⟩
end AckermannBVASS.Joint.Effective.Geometric
