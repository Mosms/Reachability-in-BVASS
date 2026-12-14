import GeometricOutput
namespace AckermannBVASS.Small

theorem total_add (x y : Vec d) : total (add x y) = total x + total y := by
  induction d with
  | zero => simp [total]
  | succ d ih =>
    have h := ih (fun j => x j.succ) (fun j => y j.succ)
    simp only [total,add,List.ofFn_succ,List.sum_cons] at h ⊢
    change (List.ofFn (fun i : Fin d => x i.succ + y i.succ)).sum = _ at h
    rw [h]
    omega

theorem fiber (E : EquationSystem n) (f : Fin d → Fin n) {x : Vec n} (h : E.cycles.holds x) :
    ∃ y, E.cycles.holds y ∧ project f y = project f x ∧
      ∀ i, y i ≤ radius E * total (project f x) := by
  obtain ⟨ps,all,rfl⟩ := E.cycle_periods _ h
  clear h
  induction ps with
  | nil => exact ⟨_,E.cycle_zero,rfl,fun _ => Nat.zero_le _⟩
  | cons p ps ih =>
    obtain ⟨z,g,e,b⟩ := ih (fun _ m => all _ (List.mem_cons_of_mem _ m))
    rw [sumList_cons,show project f (add p (sumList ps)) =
      add (project f p) (project f (sumList ps)) from rfl,total_add,Nat.mul_add]
    by_cases a : total (project f p) = 0
    · refine ⟨z,g,?_,fun i => Nat.le_trans (b i) (Nat.le_add_left ..)⟩
      rw [e]
      funext j
      have le : project f p j ≤ total (project f p) :=
        Siblings.summand (List.mem_ofFn.mpr ⟨j,rfl⟩)
      unfold add; omega
    · have m := all p List.mem_cons_self
      refine ⟨add p z,EquationSystem.cycle_add ((E.periods_correct _).mp m).1.1 g,?_,?_⟩
      · rw [← e]; rfl
      intro i
      apply Nat.add_le_add _ (b i)
      have le := Nat.mul_le_mul_left (radius E) (show 1 ≤ total (project f p) by omega)
      rw [Nat.mul_one] at le
      exact Nat.le_trans ((bounds E).2 p m i) le

theorem homogeneous_fiber (E : EquationSystem n) (z : E.homogeneous)
    (f : Fin d → Fin n) {x : Vec n} (h : E.holds x) :
    ∃ y, E.holds y ∧ project f y = project f x ∧
      ∀ i, y i ≤ radius E * total (project f x) := by
  have iff (y) : E.cycles.holds y ↔ E.holds y := by
    rw [EquationSystem.cycles_holds,EquationSystem.holds]
    apply forall_congr'; intro a
    apply forall_congr'; intro m
    rw [show a.homogeneous = a by have ha := z a m; cases a; simp_all [AffineTerm.homogeneous]]
  obtain ⟨y,g,e,b⟩ := fiber E f ((iff _).mpr h)
  exact ⟨y,(iff _).mp g,e,b⟩
end AckermannBVASS.Small
