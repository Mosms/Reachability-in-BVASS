import CompileWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS Rank

variable {T : Table D d q} {Z : Fin q → Vec d → Prop}
variable {C : Rank.Palette (grammar (system T) Z) m}


structure CatalogueSize (s : Nat) (data : Pipeline.Split T) : Prop where
  free : ∀ p, Width s (data.free p)
  count : data.extra.length ≤ s
  fields : ∀ c ∈ data.extra, norm c.base ≤ s ∧ c.modulus ≤ s

theorem finish_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {data : Pipeline.Split T},
      TableSize s T → CatalogueSize s data → ∀ (le : d ≤ D) (bin : Binary (system T)) p,
        Width (budget (max 2 D) k s)
          ((Reindex.finish (Family.solver paths) le T bin data).form p) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨a,f⟩ := (LinearBVASS.fixed 2).power x
  obtain ⟨b,g⟩ := form_cost h
  obtain ⟨c,e⟩ := (x.times x |>.plus x).plus (x.times (LinearBVASS.fixed 2))
  obtain ⟨k,w⟩ := compile_width h
  refine ⟨a+b+c+k,?_⟩
  intro s d q T data ht ds le bin p
  let i := max 2 D
  let U := budget i (a+b) s
  let V := budget i (a+b+c) s
  let solve := Family.solver (d := d) paths
  let L := mix solve (system T) data.free data.extra
  have su : s ≤ U := LinearBVASS.grow ..
  have sv : s ≤ V := LinearBVASS.grow ..
  have uv : U*U+U+U*2 ≤ V := Nat.le_trans (e U)
    (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl U)))
  have good : ∀ z, Good U (Family.formula paths (data.free z)) := by
    intro z
    apply (g _ (ds.free z).size).up
    exact subsequent _ (Nat.le_trans (f s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  have len : L.length ≤ V := by
    unfold L mix freeList
    rw [List.length_append,List.length_map]
    apply Nat.le_trans (Nat.add_le_add (PlaneRank.flat_bound _ _ (n := U) ?_) ds.count)
    · rw [List.length_finRange]
      have := Nat.mul_le_mul (Nat.le_trans ht.states su) (Nat.le_refl U)
      omega
    intro z
    rw [List.length_map]
    change ((Family.formula paths (data.free z)).colours.map _).length ≤ _
    rw [List.length_map]
    exact (good z).1
  have fields : ∀ j, norm (L.get j).base ≤ V ∧ (L.get j).modulus ≤ V := by
    intro j
    have mem := List.get_mem L j
    generalize L.get j = y at mem ⊢
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨z,_,mz⟩ := List.mem_flatMap.mp m
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mz
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
      have o := (good z).2 r mr
      exact ⟨Nat.le_trans o.2.1 (by omega),Nat.le_trans (Nat.mul_le_mul_right 2 o.1) (by omega)⟩
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.le_trans (ds.fields _ mr).1 sv,Nat.le_trans (ds.fields _ mr).2 sv⟩
  exact (w (C := L.get) (ht.up sv) (fun z => (ds.free z).up sv) len
    (fun j => (fields j).1) (fun j => (fields j).2) le p).up (subsequent k (Nat.le_refl V))
end AckermannBVASS.Joint.Effective.Geometric
