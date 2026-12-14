import PathReady
namespace AckermannBVASS.Joint
def liftTest (t : PathTest n) : Atom n := ⟨t,t.dimension,ambient t.vass⟩
theorem solved (P : Presburger n) (L : List (PathTest n)) : Nonempty (Family (Family.joint P L)) := by
  obtain ⟨F⟩ := solve gates P (L.map liftTest)
  exact ⟨F.rewriteTo (by simp [solution,tests,Family.joint,liftTest])⟩
noncomputable def nonzero (D : Nat) : Scheme.Nonzero D :=
  fun P L _ _ => Classical.choice (solved P L)
theorem colourClosure : PathFormulaColourClosure := by
  intro d F
  let A : Family F.holds := Family.union F Disjunct.holds (fun c _ => Family.disjunct (Scheme.paths (nonzero ((c.tests.map PathTest.dimension).sum))) c (fun t ht => Siblings.summand (List.mem_map.mpr ⟨t,ht,rfl⟩)))
  exact ⟨A.colours,A.covers⟩
noncomputable def engine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  Dimension.engine (nonzero D) (Patterns.branches (Inventory.generate (nonzero D)) (LabelWord.make (Scheme.paths (nonzero D)))) d le
theorem binaryClosure (rs : List (LabelledRule (Fin q) d)) (le : d ≤ D) (dim : ∀ r ∈ rs, r.label.BoundedDimension D) (bin : Rank.Binary (labelledSystem rs)) (p : Fin q) :
    ∃ F : PathFormula d, F.BoundedDimension D ∧ ∀ x, F.holds x ↔ Reach (labelledSystem rs) p x := by
  let A := engine D d le (Reindex.indexed rs dim id) (Reindex.binary rs dim id bin)
  exact ⟨(A.form p).body,(A.form p).dim,fun x => (A.spec p x).trans (Reindex.indexed_spec rs dim id id (fun _ => rfl) p x)⟩
end AckermannBVASS.Joint
namespace LinearBVASS
open AckermannBVASS
noncomputable def algorithm (d : Nat) := semanticPipeline (Joint.nonzero d)
theorem semantic (d : Nat) (w : List Bool) :
    Pipeline.run (algorithm d) w = true ↔ Encoding.language (some d) w := Pipeline.correct _ _
theorem algorithm_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (algorithm d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := path_pipeline_bound_of_simulation hd _ sim
end LinearBVASS
