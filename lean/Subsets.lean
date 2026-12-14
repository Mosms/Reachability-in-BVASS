import Inheritance

namespace AckermannBVASS.Siblings
open Trees Rows

def zerosOf (v : Vec n) := (List.finRange n).filter fun j => v j == 0

theorem zeros_spec (v : Vec n) (j : Fin n) :
    v j = 0 ↔ ∃ i, (zerosOf v).get i = j := by
  rw [← List.mem_iff_get]
  simp [zerosOf]

theorem zeros_lt (v : Vec n) (nz : v ≠ zero n) : (zerosOf v).length < n := by
  have sum := split_length (List.finRange n) (fun j => v j == 0)
  rw [List.length_finRange] at sum
  have pos : 0 < ((List.finRange n).filter fun j => !(v j == 0)).length := by
    apply List.length_pos_iff.mpr
    intro bad
    apply nz
    funext j
    by_cases h : v j = 0
    · exact h
    have m : j ∈ (List.finRange n).filter fun i => !(v i == 0) :=
      List.mem_filter.mpr ⟨List.mem_finRange _,by simp [h]⟩
    rw [bad] at m
    contradiction
  unfold zerosOf
  omega

def periods (S : LinearPresentation n) :=
  (S.flatMap Prod.snd).filter fun v => (List.finRange n).any fun j => v j != 0

theorem nonzero {S : LinearPresentation n} (h : v ∈ periods S) : v ≠ zero n := by
  intro eq
  obtain ⟨j,_,ne⟩ := List.any_eq_true.mp (List.mem_filter.mp h).2
  simp [eq,zero] at ne

theorem contains {S : LinearPresentation n} (hc : c ∈ S) (hv : v ∈ c.2) (nz : v ≠ zero n) :
    v ∈ periods S := by
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨c,hc,hv⟩,?_⟩
  apply Classical.byContradiction
  intro h
  apply nz
  funext j
  by_cases e : v j = 0
  · exact e
  have t : (List.finRange n).any (fun i => v i != 0) = true := List.any_eq_true.mpr
    ⟨j,List.mem_finRange _,by simp [e]⟩
  exact (h t).elim

variable {sel : Fin n → Fin d} {T : Table D d q} {b : Vec n} (S : LinearPresentation n)

def childrenFor (f : ∀ v ∈ periods S,
    Output (fun i => sel ((zerosOf v).get i)) T (project (zerosOf v).get b)) :
    List (Child sel T b) :=
  (periods S).attach.map fun v => ⟨_,(zerosOf v.val).get,f v.val v.property⟩

theorem included_children (solve : Unary.Solver D d) (f : ∀ v ∈ periods S,
    Output (fun i => sel ((zerosOf v).get i)) T (project (zerosOf v).get b)) :
    Includes (past solve (childrenFor (sel := sel) (T := T) (b := b) S f)) S := by
  intro c hc v hv nz
  have h := contains hc hv nz
  let z : {w // w ∈ periods S} := ⟨v,h⟩
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨z,List.mem_attach ..,rfl⟩,rfl⟩,zeros_spec v⟩

end AckermannBVASS.Siblings
