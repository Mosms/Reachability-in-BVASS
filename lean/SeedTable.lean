import PatchCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}

structure Seeds (T : Table D d q) (L : List (Mark q d)) : Prop where
  real : ∀ u ∈ L, Reach (system T) u.1 u.2
  side : ∀ u ∈ L, Residue.side T u.1
  cover : ∀ p, Residue.side T p → ∀ x, Reach (system T) p x → listed id L p x

def seedList (solve : Unary.Solver D d) {b : Vec d} (A : Output id T b) :=
  A.marks.filter fun u => Active.test solve T u.1

theorem seed_list (solve : Unary.Solver D d) {b : Vec d} (A : Output id T b) :
    Seeds T (seedList solve A) := by
  constructor
  · intro u m
    obtain ⟨x,h,e⟩ := A.real _ (List.mem_filter.mp m).1
    exact e ▸ (show Reach (system T) u.1 (project id x) from h)
  · exact fun _ m => (Active.test_spec ..).mp (List.mem_filter.mp m).2
  intro p side x run
  obtain ⟨u,m,e,le⟩ := A.cover _ _ run
  exact ⟨u,List.mem_filter.mpr ⟨m,(Active.test_spec ..).mpr (show Residue.side T u.1 from
    (show u.1 = p from e).symm ▸ side)⟩,e,le⟩

theorem side_iff (p : Fin q) : Residue.side (withLeaves T L) p ↔ Residue.side T p := by
  simp only [Residue.side,leaf_rule]

theorem seed_binary (bin : Binary (system T)) (L : List (Mark q d)) :
    Binary (system (withLeaves T L)) := by
  intro z mem
  obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
  rcases List.mem_append.mp m with m | m
  · exact bin _ (List.mem_map.mpr ⟨t,m,rfl⟩)
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  exact Nat.zero_le _

theorem Seeds.live (h : Seeds T L) (live : SideLeaves T) : SideLeaves (withLeaves T L) := by
  rintro p x (bad | ⟨a,⟨b,X,y,mem,ok,eq⟩,e⟩)
  · contradiction
  obtain ⟨t,m,u⟩ := List.mem_map.mp mem
  apply (side_iff _).mpr
  rcases List.mem_append.mp m with m | m
  · exact live p x (.inr ⟨a,⟨b,X,y,List.mem_map.mpr ⟨t,m,u⟩,ok,eq⟩,e⟩)
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  have f : z.1 = p := congrArg Transition.target (Prod.mk.inj u).1
  exact f ▸ h.side _ mz

theorem Seeds.connected (h : Seeds T L) (g : Dimension.Strong T) :
    Dimension.Strong (withLeaves T L) := by
  unfold Dimension.Strong; rw [leaf_edges h.real]; exact g

theorem Seeds.rank (h : Seeds T L) (r : Dimension.Bound T k) :
    Dimension.Bound (withLeaves T L) k := by
  unfold Dimension.Bound; rw [leaf_edges h.real]; exact r

theorem Seeds.high (h : Seeds T L) (cof : ∀ p, Cofinal (system T) p) :
    ∀ p, Cofinal (system (withLeaves T L)) p := by
  intro p b
  obtain ⟨x,m,l⟩ := cof p b
  exact ⟨x,(withLeaves_spec h.real).mpr m,l⟩

def Seeded (T : Table D d q) :=
  ∀ p, Residue.side T p → ∀ x, Reach (system T) p x →
    ∃ y, Height.small (system T) 1 p y ∧ dominates x y

theorem Seeds.seeded (h : Seeds T L) : Seeded (withLeaves T L) := by
  intro p side x run
  obtain ⟨⟨u,y⟩,m,e,l⟩ := h.cover p ((side_iff _).mp side) _ ((withLeaves_spec h.real).mp run)
  change u = p at e
  subst u
  exact ⟨y,cached_leaf T m,l⟩
end AckermannBVASS.Joint.Effective.Geometric
