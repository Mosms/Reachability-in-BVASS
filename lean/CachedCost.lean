import CombineCost
namespace AckermannBVASS.Inventory
open Relations Rows Siblings Trees LinearBVASS Joint.Effective.Geometric

variable {T : Table D d q} {sel : Fin n → Fin d} {b : Vec n}

theorem cached_size {solve : Unary.Solver D d} {out : Output sel T b}
    (eq : restrictList sel out.entries = out.marks)
    (len : out.entries.length ≤ s) (sm : ∀ z ∈ out.entries, norm z.2 ≤ s)
    (h : ∀ p, Width s (out.failure p)) : FitsOutput solve s out := by
  refine ⟨?_,?_,h⟩
  · rw [Output.lifts,List.length_map,List.length_attach]
    apply Nat.le_trans (List.length_filter_le ..)
    rw [← eq,restrictList,List.length_map]; exact len
  intro u m
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp m
  change norm (out.retrieve solve z).val ≤ _
  rw [Output.retrieve]
  split
  · rename_i w e
    exact sm w (cache_hit e).1
  rename_i e
  exact False.elim (cache_miss e (eq.symm ▸ (List.mem_filter.mp z.property).1))

theorem empty_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → ∀ (sel : Fin 0 → Fin d) (b : Vec 0),
    let solve := Family.solver (d := d) paths
    FitsOutput solve (budget (max 2 D) k s) (Siblings.empty solve sel T b) := by
  obtain ⟨i,f⟩ := empty_entries h
  refine ⟨i,?_⟩
  intro s d q T a sel b solve
  apply cached_size rfl _ (f a sel b)
  · intro p
    exact Width.union ([] : List (Form D d)) id (s := budget (max 2 D) i s)
      (fun _ m => False.elim (List.not_mem_nil m)) |>.up (by simp)
  change (lifts sel 0 (Store.bounded T) solve).length ≤ _
  apply Nat.le_trans (List.length_filterMap_le ..)
  rw [box_size,Nat.pow_zero,Nat.mul_one]
  exact Nat.le_trans a.states (LinearBVASS.grow ..)

def errorWidth (s : Nat) := 2+(s+((s+1)^s+fibreWidth s))

theorem error_elem : Elementary id errorWidth := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have f := fibre_elem
  unfold errorWidth; elem_nat

theorem error_size (solve : Unary.Solver D d) (sel : Fin n → Fin d) (b : Vec n)
    {E F : Sets D d q} (M : List (Mark q n)) (a : TableSize s T)
    (l : n ≤ s) (r : H ≤ s) (e : ∀ p, Width s (E p)) (f : ∀ p, Width s (F p))
    (p : Fin q) : Width (errorWidth s) (errors solve sel T b H F E M p) := by
  unfold errors errorWidth
  apply Width.union [true,false] (s := s+((s+1)^s+fibreWidth s))
  intro i _
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte,selectBox]
    apply Width.up (Width.union _ _ (s := fibreWidth s) ?_)
    · apply Nat.le_trans _ (Nat.le_add_left ..)
      apply Nat.add_le_add_right
      apply Nat.le_trans (List.length_filter_le ..)
      rw [Small.box_length]
      exact Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ r) _)
        (Nat.pow_le_pow_right (Nat.succ_pos _) l)
    intro z m
    exact fibre_size sel a.ambient a.dim l (f p) z (Joint.norm_upper _ (fun i =>
      Nat.le_trans ((boxVectors_correct ..).mp (List.mem_filter.mp m).1 i) r))
  exact (e p).up (Nat.le_add_right ..)
end AckermannBVASS.Inventory
