import SeedProgram
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}

def seedSize (s : Nat) := s+s+(s+s*2+1+s)

theorem seeds_size (ht : TableSize s T) (l : L.length ≤ s)
    (small : ∀ u ∈ L, norm u.2 ≤ s) : TableSize (seedSize s) (withLeaves T L) := by
  have up : s ≤ seedSize s := by unfold seedSize; omega
  have u := ht.up up
  refine ⟨u.dim,u.ambient,u.states,?_,?_,?_,?_⟩
  · rw [withLeaves,List.length_append,List.length_map]
    exact Nat.le_trans (Nat.add_le_add ht.rows l) (Nat.le_add_right ..)
  · intro z m
    rcases List.mem_append.mp m with m | m
    · exact u.arity _ m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact Nat.zero_le _
  · intro z m
    rcases List.mem_append.mp m with m | m
    · exact u.updates _ m
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    exact fun _ => Nat.zero_le _
  intro z m
  rcases List.mem_append.mp m with m | m
  · exact u.labels _ m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  have := ht.dim
  have := ht.ambient
  exact (point_size v.2 (small _ mv)).up (by unfold seedSize; omega)

theorem prefill_size {paths : Family.Paths D} (h : PathLimit paths)
    {low : Lower D (d+1) r} (di : max 2 D ≤ i) (le : d+1 ≤ D) (ctrl : WidthAtLevel i low) :
    ∃ k, ∀ {s q} {T : Table D (d+1) q} (bin : Binary (system T)) (g : Dimension.Strong T)
      (live : SideLeaves T) (cof : ∀ p, Cofinal (system T) p) (pair : ∃ p, Residue.side T p)
      (rank : Dimension.Bound T (r+1)), TableSize s T →
      TableSize (budget i k s) (withLeaves T
        (prefill paths (Family.solver paths) T bin g live cof pair rank low).val) := by
  obtain ⟨a,u⟩ := ctrl
  obtain ⟨b,w⟩ := ranked_budget h a
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id seedSize := by unfold seedSize; elem_nat
  obtain ⟨k,f⟩ := y
  refine ⟨b+k,?_⟩
  intro s q T bin g live cof pair rank ht
  let solve := Family.solver (d := d+1) paths
  let o := Dimension.pick solve T pair
  let G := supply T bin paths g o.val
  have z := trim_size (w g o.val di le ht rank bin o.property (cof o.val) G.gen G.tour live low
    (fun s _ => u s))
  have inc : seedSize (budget i b s) ≤ budget i (b+k) s :=
    Nat.le_trans (f _) (Nat.le_trans (mono (Nat.le_trans (Nat.le_max_left ..) di)
      (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl _)))
  apply TableSize.up _ inc
  apply seeds_size (ht.up (LinearBVASS.grow ..))
  · exact Nat.le_trans (List.length_filter_le ..) z.length
  exact fun _ m => z.small _ (List.mem_filter.mp m).1
end AckermannBVASS.Joint.Effective.Geometric
