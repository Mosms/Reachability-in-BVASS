import SupportedEntry

namespace AckermannBVASS.LabelWord
open Rank Rows Dimension Marks Patterns

variable {T : Table D d q} {H : Fin m → Effect d} {C : Core T r H}
  {p : Fin q} {s : Unary.Solver D d}

theorem pattern (paths : Family.Paths D) (R : Ray C s p) : Nonempty (Pattern C s p R) := by
  have each (B : Bundle R) := entry R B
  obtain ⟨K,h⟩ := Tail.uniform (bundles R paths) each
  have build (k) (le : K ≤ k) (Z) (small : Covers T k Z)
      (safe : ∀ r x, Z r x → Reach (system T) r x) :
      ∃ E : List (Entry (grammar (system T) Z)),
      ∀ h x (t : Run q d) u, t.root.1 = tag p true → t.Valid (Expand.plain T) →
      t.height ≤ R.depth → Batch.Layout (Marks.restricted (grammar (system T) Z) (h-1)) t u →
      Trace (Batch.blank d) (Batch.full u) (intVec x) → dominates x (add R.base R.step) →
      high H (add R.base R.step) t.root.2 → ∃ e ∈ E, e.fits p x t u := by
    let f := fun a : {B // B ∈ bundles R paths} =>
      Classical.choose (h k le a.val a.property Z small safe)
    refine ⟨(bundles R paths).attach.map f,?_⟩
    intro i x t u rt vt ht layout _ dom hi
    obtain ⟨B,mem,ok⟩ := record R paths rt vt ht layout hi
    exact ⟨_,List.mem_map.mpr ⟨⟨B,mem⟩,List.mem_attach ..,rfl⟩,
      Classical.choose_spec (h k le B mem Z small safe) t u x ok dom⟩
  exact ⟨⟨K,fun k le Z small safe =>
    ⟨_,Classical.choose_spec (build k le Z small safe)⟩⟩⟩

noncomputable def make (paths : Family.Paths D) : Patterns.Make D :=
  fun _ _ _ _ R => Classical.choice (pattern paths R)

end AckermannBVASS.LabelWord

namespace LinearBVASS
open AckermannBVASS

noncomputable def semanticPipeline (paths : Scheme.Nonzero d) :=
  patternPipeline paths (LabelWord.make (Scheme.paths paths))

theorem path_pipeline_bound_of_simulation (hd : 2 ≤ d) (paths : Scheme.Nonzero d)
    (sim : Simulation (semanticPipeline paths)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) :=
  pattern_bound_of_simulation hd paths (LabelWord.make (Scheme.paths paths)) sim

end LinearBVASS
