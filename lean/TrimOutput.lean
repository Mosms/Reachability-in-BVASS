import RankedBudget
namespace AckermannBVASS.Siblings
open Rows
variable {T : Table D d q} {sel : Fin n → Fin d} {b : Vec n}

def Output.trim (A : Output sel T b) : Output sel T b := by
  have real : Real sel T (minimal A.marks) :=
    fun z m => A.real z (List.mem_filter.mp m).1
  have cover : ∀ p x, Reach (system T) p x → listed sel (minimal A.marks) p x := by
    intro p x run
    obtain ⟨z,hz,le⟩ := dominated_minimal
      (show projection sel T p (project sel x) from ⟨x,run,rfl⟩)
    exact ⟨(p,z),(A.minima p z).mpr hz,rfl,le⟩
  exact ⟨_,A.failure,real,cover,minimal_spec real cover,A.exactAt,A.entries,A.valid,
    fun z m => A.miss z (List.mem_filter.mp m).1⟩

end AckermannBVASS.Siblings
namespace AckermannBVASS.Joint.Effective.Geometric
open Siblings Rows Inventory
variable {T : Table D d q} {b : Vec d}

structure MarkSize (s : Nat) (A : Output id T b) : Prop where
  length : A.marks.length ≤ s
  small : ∀ z ∈ A.marks, norm z.2 ≤ s
  failure : ∀ p, Width s (A.failure p)

theorem trim_size {solve : Unary.Solver D d} {A : Output id T b}
    (h : FitsOutput solve s A) : MarkSize s A.trim := by
  refine ⟨?_,?_,h.2.2⟩
  · have l := h.1
    rw [Output.lifts,List.length_map,List.length_attach] at l
    exact l
  rintro ⟨p,z⟩ mem
  obtain ⟨x,m,rfl⟩ := (A.lifts_spec solve p z).mpr ((A.minima p z).mp mem)
  exact h.2.1 _ m
end AckermannBVASS.Joint.Effective.Geometric
