import AckermannBVASS.Dickson

namespace AckermannBVASS

abbrev Mark (q d : Nat) := Fin q × Vec d

def Mark.le (x y : Mark q d) : Prop := x.1 = y.1 ∧ dominates y.2 x.2

def Mark.leB (x y : Mark q d) : Bool :=
  (x.1 == y.1) && (List.finRange d).all (fun j => x.2 j ≤ y.2 j)

theorem Mark.leB_correct (x y : Mark q d) : x.leB y = true ↔ x.le y := by
  simp only [Mark.leB,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,Mark.le,dominates]
  exact ⟨fun h => ⟨h.1,fun j => h.2 j (List.mem_finRange _)⟩,fun h => ⟨h.1,fun j _ => h.2 j⟩⟩

def BasisCovers (basis : List (Mark q d)) (y : Mark q d) : Prop :=
  ∃ x ∈ basis, x.le y

def basisCoversB (basis : List (Mark q d)) (y : Mark q d) : Bool :=
  basis.any (fun x => x.leB y)

theorem basisCoversB_correct (basis : List (Mark q d)) (y : Mark q d) :
    basisCoversB basis y = true ↔ BasisCovers basis y := by
  simp [basisCoversB,BasisCovers,List.any_eq_true,Mark.leB_correct]

theorem BasisCovers.grow {basis : List (Mark q d)} {x y : Mark q d}
    (h : BasisCovers basis x) (xy : x.le y) : BasisCovers basis y := by
  obtain ⟨z,hz,eq,dom⟩ := h
  exact ⟨z,hz,eq.trans xy.1,dominates_trans xy.2 dom⟩

def FreshInsert (after before : List (Mark q d)) : Prop :=
  ∃ x, after = x::before ∧ ¬ BasisCovers before x

private theorem next_not_acc {α : Sort u} {r : α → α → Prop} {x : α}
    (h : ¬ Acc r x) : ∃ y, r y x ∧ ¬ Acc r y := by
  classical
  by_cases ext : ∃ y, r y x ∧ ¬ Acc r y
  · exact ext
  · exact False.elim (h (Acc.intro x (fun y hy =>
      Classical.byContradiction (fun hn => ext ⟨y,hy,hn⟩))))

/-- Dickson termination for insertions of new minimal demands. -/
theorem fresh_wellFounded (q d : Nat) : WellFounded (FreshInsert (q := q) (d := d)) := by
  classical
  refine ⟨fun base => Classical.byContradiction fun bad => ?_⟩
  let NonAcc := { L : List (Mark q d) // ¬ Acc FreshInsert L }
  let next : NonAcc → NonAcc := fun b =>
    ⟨Classical.choose (next_not_acc b.property), (Classical.choose_spec (next_not_acc b.property)).2⟩
  let orbit : Nat → NonAcc := fun n => Nat.rec ⟨base,bad⟩ (fun _ b => next b) n
  have link (n : Nat) : FreshInsert (orbit (n+1)).val (orbit n).val :=
    (Classical.choose_spec (next_not_acc (orbit n).property)).1
  let value : Nat → Mark q d := fun n => Classical.choose (link n)
  have isCons (n : Nat) : (orbit (n+1)).val = value n :: (orbit n).val :=
    (Classical.choose_spec (link n)).1
  have fresh (n : Nat) : ¬ BasisCovers (orbit n).val (value n) :=
    (Classical.choose_spec (link n)).2
  have prior (i j : Nat) (gt : i < j) : value i ∈ (orbit j).val := by
    induction j with
    | zero => omega
    | succ j ih =>
      rw [isCons j]
      by_cases eq : i = j
      · subst i
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (by omega))
  obtain ⟨i,j,hij,eq,dom⟩ := coloured_dickson (fun n => (value n).1) (fun n => (value n).2)
  exact fresh j ⟨value i,prior i j hij,eq,dom⟩

end AckermannBVASS
