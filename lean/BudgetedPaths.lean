import BoundedJoint
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def first (f : Nat → Nat) (h : ∃ k, f k ≤ k) (i : Nat) (prior : ∀ j < i, j < f j) :
    {k // f k ≤ k ∧ ∀ j, f j ≤ j → k ≤ j} :=
  if e : f i ≤ i then
    ⟨i,e,fun j g => Nat.le_of_not_lt (fun l => Nat.not_le_of_lt (prior j l) g)⟩
  else first f h (i+1) (by
    intro j l
    by_cases eq : j = i
    · subst j; omega
    exact prior j (by omega))
termination_by Classical.choose h - i
decreasing_by
  have w := Classical.choose_spec h
  have l : i ≤ Classical.choose h := Nat.le_of_not_lt (fun t => Nat.not_le_of_lt (prior _ t) w)
  have ne : i ≠ Classical.choose h := by intro a; rw [a] at e; contradiction
  omega

def probe (A : List (Atom n)) (P : Presburger n) (k : Nat) :=
  prepWork (allWork k k) k A P

def clocks (A : List (Atom n)) (P : Presburger n) (h : ∃ k, probe A P k ≤ k) :=
  first (probe A P) h 0 (by simp)

def solveAt (A : List (Atom n)) (P : Presburger n) (h : ∃ k, probe A P k ≤ k) :
    Family (solution P A) :=
  let t := clocks A P h
  have done := prep_enough (all_enough t.val t.val) t.val A P (by
    simp only [Nat.min_self]; exact t.property.1)
  boundedPrep (boundedAll t.val t.val) t.val A P done

theorem formula_exists (P : Presburger n) : ∃ s, Sized s P := by
  suffices h : ∃ b, BitsOk b P by
    obtain ⟨b,h⟩ := h
    exact ⟨_,Nat.le_add_left (nodes P) b,h.up (Nat.le_add_right ..)⟩
  induction P with
  | le a b | equal a b =>
    exact ⟨b.natAbs+edgeMagnitude a,Nat.le_add_right ..,
      fun j => Nat.le_trans (edge_abs_le a j) (Nat.le_add_left ..)⟩
  | congruent a b m =>
    exact ⟨b.natAbs+edgeMagnitude a+m,⟨by dsimp; omega,
      fun j => Nat.le_trans (edge_abs_le a j) (by omega)⟩,Nat.le_add_left ..⟩
  | and _ _ ih jh | or _ _ ih jh =>
    obtain ⟨b,u⟩ := ih
    obtain ⟨c,v⟩ := jh
    exact ⟨b+c,u.up (by omega),v.up (by omega)⟩
  | not _ ih | existsNat _ ih => exact ih

theorem enough_paths (D : Nat) (P : Presburger n) (L : List (PathTest n))
    (d : ∀ t ∈ L, t.dimension ≤ D) :
    ∃ k, probe (L.map liftTest) P k ≤ k := by
  obtain ⟨s,p⟩ := formula_exists P
  let a := (L.map fun t => PlaneRank.size t.vass).sum
  have u : Fits D (a+s+L.length+n+D) (L.map liftTest) P := by
    refine ⟨?_,by rw [List.length_map]; omega,by omega,by omega,p.up (by omega)⟩
    intro b m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    have le : PlaneRank.size t.vass ≤ a := Siblings.summand (List.mem_map.mpr ⟨_,h,rfl⟩)
    exact ⟨d t h,Nat.le_trans le (by omega)⟩
  obtain ⟨k,h⟩ := complete_calls D
  have r : ∀ t ∈ L.map liftTest, t.rank ≤ D := by
    intro t m
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
    exact d t h
  exact ⟨_,(h u r).2⟩

def pathsWithClock (D : Nat) : Family.Paths D := by
  intro n P L _ d
  exact (solveAt _ _ (enough_paths D P L d)).rewriteTo
    (by simp [solution,tests,Family.joint,liftTest])

def probeTotal (A : List (Atom n)) (P : Presburger n) (k : Nat) :=
  ((List.range (k+1)).map (probe A P)).sum + probe A P k

theorem probe_cost (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ a ∈ A, a.rank ≤ R) → ∀ h,
    let t := (clocks A P h).val
    t ≤ budget (max 2 R) k s ∧ probeTotal A P t ≤ budget (max 2 R) k s := by
  obtain ⟨i,g⟩ := path_calls D
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨j,b⟩ := ((x.plus (LinearBVASS.fixed 1)).times x).plus x
  refine ⟨i+j,?_⟩
  intro s n R A P p r h
  let u := budget (max 2 R) i s
  have c (l) : probe A P l ≤ u := g p r l l l
  have e := (clocks A P h).property.2 u (c u)
  have le : (u+1)*u+u ≤ budget (max 2 R) (i+j) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b u) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨by omega,Nat.le_trans (Nat.add_le_add ?_ (c _)) le⟩
  apply Nat.le_trans (PlaneRank.sum_map _ _ (fun a _ => c a))
  rw [List.length_range]
  exact Nat.mul_le_mul_right _ (Nat.succ_le_succ e)
end AckermannBVASS.Joint.Effective.Geometric
