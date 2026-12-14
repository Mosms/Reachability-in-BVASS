import Arithmetic
namespace AckermannBVASS.Joint.Effective

def axis (i : Fin n) : Vec n := fun j => if i = j then 1 else 0

theorem coordinates (L : List (Fin n)) (nd : L.Nodup) (x : Vec n) :
    ∃ c, ∀ j, monoidSum (L.map axis) c j = if j ∈ L then x j else 0 := by
  induction L with
  | nil => exact ⟨fun _ => 0,by simp [monoidSum]⟩
  | cons i L ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨c,h⟩ := ih nd
    change ∃ c, ∀ j, monoidSum (axis i :: L.map axis) c j = if j ∈ i::L then x j else 0
    refine ⟨Fin.cases (x i) c,fun j => ?_⟩
    rw [monoidSum_cons]
    by_cases e : i = j
    · subst j; simp [add,nsmul,axis,h,ne]
    · simp [add,nsmul,axis,h,e,Ne.symm e]

def universal (P : Presburger n) (yes : ∀ x, P.holds x) : Family P.holds := by
  let C := linearColour (zero n) ((List.finRange n).map axis) P.holds (fun x _ => yes x)
  refine ⟨[C],fun x _ => ⟨C,by simp,?_⟩⟩
  obtain ⟨c,h⟩ := coordinates _ (List.nodup_finRange n) x
  exact ⟨c,by funext j; simp [add,zero,h]⟩

def simpleFilter (P : Presburger n) : Family P.holds :=
  match P with
  | .equal a b =>
    if h : (∀ j, a j = 0) ∧ b = 0 then
      universal (.equal a b) (by
        rw [funext h.1,h.2]
        exact fun x => (Presburger.all_correct [] x).mpr (by simp))
    else Family.arithmetic _
  | P => Family.arithmetic P

end AckermannBVASS.Joint.Effective
