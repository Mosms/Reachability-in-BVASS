import RowSize
namespace AckermannBVASS.Small

theorem emptyPeriod {x : Vec n} (min : Minimal (fun y => EquationSystem.holds [] y ∧ y ≠ zero n) x) :
    ∀ j, x j ≤ 1 := by
  intro j
  by_cases h : x j = 0
  · omega
  let v : Vec n := fun i => if i = j then 1 else 0
  have nz : v ≠ zero n := fun e => by have := congrFun e j; simp [v,zero] at this
  have sub : dominates x v := by
    intro i
    by_cases e : i = j
    · subst i; simp [v]; omega
    simp [v,e]
  have same := min.2 v ⟨by simp [EquationSystem.holds],nz⟩ sub
  rw [← same]; simp [v]

theorem nz_up {b x : Vec n} (nz : b ≠ zero n) (h : dominates x b) : x ≠ zero n := by
  intro e
  subst x
  apply nz
  funext i
  exact Nat.eq_zero_of_le_zero (h i)

theorem bounds (E : EquationSystem n) :
    (∀ x ∈ E.bases, ∀ j, x j ≤ radius E) ∧
    (∀ x ∈ E.periods, ∀ j, x j ≤ radius E) := by
  induction E with
  | nil =>
    constructor
    · intro x m j
      have min := (EquationSystem.bases_correct ..).mp m
      have h := min.2 (zero _) (by simp [EquationSystem.holds]) (fun _ => Nat.zero_le _)
      rw [← h]; exact Nat.zero_le _
    · intro x m
      exact emptyPeriod ((EquationSystem.periods_correct ..).mp m)
  | cons a tail ih =>
    let E : EquationSystem n := tail
    have all (p) (m : p ∈ E.periods) :
        E.cycles.holds p ∧ p ≠ zero n ∧ ∀ i, p i ≤ radius E :=
      ⟨((E.periods_correct _).mp m).1.1,((E.periods_correct _).mp m).1.2,ih.2 p m⟩
    constructor
    · intro x m
      have min := (EquationSystem.bases_correct ..).mp m
      have hx : E.holds x := fun c h => min.1 c (List.mem_cons_of_mem _ h)
      obtain ⟨b,hb,le⟩ := dominated_minimal hx
      obtain ⟨ps,mem,eq⟩ := E.cycle_periods _ (EquationSystem.solution_subtract hx hb.1 le)
      have irr : irreducible E a x b := no_repeat (fun _ => True)
        ⟨⟨min.1,trivial⟩,fun y hy => min.2 y hy.1⟩ (fun _ _ => trivial)
      rw [radius]
      exact base_size irr (min.1 a List.mem_cons_self) hb.1
        (ih.1 _ ((E.bases_correct _).mpr hb)) (radius_pos E)
        (by rw [eq,add_subtract_eq le]) (fun p h => all _ (mem p h))
    · intro x m
      have min := (EquationSystem.periods_correct ..).mp m
      have hx : E.cycles.holds x := fun c h => min.1.1 c (List.mem_cons_of_mem _ h)
      obtain ⟨ps,mem,eq⟩ := E.cycle_periods _ hx
      cases ps with
      | nil => exact False.elim (min.1.2 eq.symm)
      | cons b ps =>
        obtain ⟨hb,nz,sm⟩ := all b (mem b List.mem_cons_self)
        have irr : irreducible E.cycles a.homogeneous x b :=
          no_repeat (fun y => y ≠ zero n) min (fun _ => nz_up nz)
        rw [radius]
        have h := base_size irr (min.1.1 a.homogeneous List.mem_cons_self) hb sm
          (radius_pos E) (ps := ps) (by rw [← eq,sumList_cons]) (by
            intro p hp
            obtain ⟨ok,ne,small⟩ := all p (mem _ (List.mem_cons_of_mem _ hp))
            refine ⟨?_,ne,small⟩
            apply (EquationSystem.cycles_holds ..).mpr
            intro c hc
            obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
            exact (EquationSystem.cycles_holds ..).mp ok u hu)
        have le : weight a.homogeneous ≤ weight a := by
          simp [weight,AffineTerm.homogeneous]
        exact fun j => Nat.le_trans (h j) (Nat.mul_le_mul_right _
          (Nat.succ_le_succ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))))
end AckermannBVASS.Small
