import BundleSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory
variable {T : Table D d q} {solve : Unary.Solver D d} {p r : Fin q} {w : List (Effect d)}

theorem lifted_update (ht : TableSize s T) {t} (m : t ∈ lifted T k) (j : Fin d) :
    (t.edge.update j).natAbs ≤ s := by
  obtain ⟨a,b⟩ := table_rows ht
  rcases List.mem_append.mp m with e | e
  · exact a.update _ e _
  obtain ⟨i,_,z⟩ := List.mem_flatMap.mp e
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp z
  exact (b i).update _ hv _

theorem short_lower (ht : TableSize s T) {a : Effect d} (e : short T k p r a) (j : Fin d) :
    -(s : Int) ≤ a j := by
  obtain ⟨t,m,_,_,v,_,rfl⟩ := (lifted_spec ..).mpr e
  have := lifted_update ht m j
  simp only [addEffect,intVec]; omega

theorem graph_edge (ht : TableSize s T) {a : Effect d} (e : short T k p r a)
    {b : Nat} (bound : ∀ j, a j ≤ (b : Int)) (hk : k ≤ l) (le : b+s ≤ l) :
    (Executable.graph solve T l).edge p r a := by
  obtain ⟨t,m,i,j,v,hv,rfl⟩ := (lifted_spec ..).mpr (weaken hk e)
  refine List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨v,List.mem_filter.mpr
    ⟨(boxVectors_correct ..).mpr ?_,(Rows.query_spec ..).mpr hv⟩,?_⟩⟩
  · intro z
    have := lifted_update ht m z
    have y := bound z
    simp only [addEffect,intVec] at y
    omega
  simp only [i,j]; rfl

theorem walk_lower (ht : TableSize s T) (path : EffectWalk (short T k) p r w) (j : Fin d) :
    -((w.length*s : Nat) : Int) ≤ wordEffect w j ∧
      ∀ a ∈ w, a j ≤ wordEffect w j + ((w.length*s : Nat) : Int) := by
  induction path with
  | nil => simp [wordEffect]
  | cons e path ih =>
    have u := short_lower ht e j
    simp only [wordEffect_cons,addEffect,List.length_cons,Nat.succ_mul,Int.natCast_add]
    constructor
    · omega
    intro a m
    rcases List.mem_cons.mp m with rfl | m
    · omega
    have := ih.2 a m
    omega

theorem graph_walk (ht : TableSize s T) (path : EffectWalk (short T k) p r w)
    {b : Nat} (bound : ∀ j, wordEffect w j ≤ (b : Int)) (hk : k ≤ l) (le : b+w.length*s+s ≤ l) :
    EffectWalk (Executable.graph solve T l).edge p r w := by
  have small (a) (m : a ∈ w) (j) : a j ≤ ((b+w.length*s : Nat) : Int) := by
    have := (walk_lower ht path j).2 a m
    have := bound j
    omega
  suffices aux : ∀ {p r v}, EffectWalk (short T k) p r v → v ⊆ w →
      EffectWalk (Executable.graph solve T l).edge p r v from aux path (List.Subset.refl _)
  intro i j v run
  induction run with
  | nil => exact fun _ => .nil
  | cons e _ ih =>
    intro sub
    exact .cons (graph_edge ht e (small _ (sub List.mem_cons_self)) hk le)
      (ih (List.subset_of_cons_subset sub))

theorem graph_word_weight (ht : TableSize s T)
    (path : EffectWalk (Executable.graph solve T k).edge p r w) :
    wordMagnitude w ≤ w.length*(d*(s+k)) := by
  induction path with
  | nil => exact Nat.zero_le _
  | cons e _ ih =>
    obtain ⟨t,m,h⟩ := List.mem_flatMap.mp e
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp h
    have b := (boxVectors_correct ..).mp (List.mem_filter.mp hx).1
    obtain ⟨_,_,rfl⟩ := Edge.mk.inj eq
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add _ ih
    apply edge_upper
    intro j
    exact Nat.le_trans (Int.natAbs_add_le ..)
      (Nat.add_le_add (lifted_update ht m j) (by simpa [intVec] using b j))
end AckermannBVASS.Joint.Effective.Geometric
