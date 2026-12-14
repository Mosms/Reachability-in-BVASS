import ReturnFields
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def FieldLimit (D k : Nat) := ∀ {s n} {A : List (Atom n)} {P : Presburger n},
  Fits D s A P → ∀ L ∈ Charts.arith (guarded P A), ∀ {V l}, Shifts A L V l →
    ∀ (inc : Admits A V) (ps : Packs V A), select V A inc = .inr ps →
    ∀ c ∈ (ps.deep V A).val.2, Fields (budget 2 k s) c

theorem field_limit (D : Nat) : ∃ k, FieldLimit D k := by
  obtain ⟨i,g⟩ := chart_stage D
  obtain ⟨j,h⟩ := deep_fields
  refine ⟨i+j,?_⟩
  intro s n A P a L m V l t inc ps e
  obtain ⟨_,base,per,v⟩ := (g a.graphs a.count a.arity a.formula).2 L m t
  obtain ⟨b,u,w,_⟩ := v _ ⟨inc,ps,e,rfl⟩
  unfold budget; rw [iterate_add]
  exact h inc e per base (Nat.le_trans a.count (grow ..)) (Nat.le_trans w u)

variable {A : List (Atom n)} {P : Presburger n}

theorem normal_fields (cost : ∀ {s n r} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Fits D s A P → Exit A P B Q → Fits D (budget 2 a s) B Q)
    (deep : FieldLimit D j) (p : Fits D s A P) (ok : ∀ t ∈ A, Normal t)
    (rank : ∀ t ∈ A, t.rank ≤ m+2) (cap : charge a (counts (A.map Atom.rank) m) s ≤ u)
    (fuel k : Nat) (h : allDone fuel k A P) :
    SmallFields (budget 2 j u) (boundedAll fuel k A P h) := by
  induction k generalizing n s with
  | zero => contradiction
  | succ k ih =>
    rw [boundedAll]
    apply node_fields
    intro L l V r path inc
    constructor
    · intro ps e c r'
      have su := Nat.le_trans (grow ..) (Nat.le_trans (reserve ..) cap)
      exact (deep p L l path inc ps e c r').up (mono (Nat.le_refl _) (Nat.le_refl _) su)
    intro z e c mem g
    apply prep_fields _ Trace.start
    intro n' l' B Q t f w
    have out : Exit A P B Q := ⟨ok,L,l,V,r,path,inc,z,e,c,mem,l',t⟩
    have v := cost p out
    have len : (B.map Atom.rank).length ≤ budget 2 a s := by rw [List.length_map]; exact v.count
    have lim := spend (out.group.falls rank) (by rw [size,size]) (Nat.le_refl _) (fits _ len)
    exact ih v f (out.group.limits rank) (Nat.le_trans lim cap) w

theorem fields_cost (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ t ∈ A, t.rank ≤ R) → ∀ h,
    SmallFields (budget (max 2 R) k s) (solveAt A P h) := by
  obtain ⟨a,cost⟩ := exit_cost D
  obtain ⟨j,deep⟩ := field_limit D
  obtain ⟨i,g⟩ := trace_fit D
  refine ⟨i+a+j,?_⟩
  intro s n R A P p rank h
  unfold solveAt
  dsimp only
  apply prep_fields _ Trace.start
  intro m k B Q path ok r
  have v := g p path
  have len : (B.map Atom.rank).length ≤ budget 2 i s := by rw [List.length_map]; exact v.count
  have cap : charge a (counts (B.map Atom.rank) (R-2)) (budget 2 i s) ≤ budget (max 2 R) (i+a) s := by
    have y := charge_bound a _ (fits (R-2) len)
    rw [size,show 2+(R-2) = max 2 R by omega] at y
    apply Nat.le_trans y
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  intro c l
  have z := normal_fields cost deep v ok (fun a m => Nat.le_trans (path.steps.limits rank a m)
    (by omega)) cap _ _ r c l
  apply z.up
  unfold budget; rw [iterate_add (a := i+a)]
  exact mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)

theorem joint_size (D : Nat) : ∃ k, ∀ {s n} (L : List (PathTest n)) (P : Presburger n)
    (nonempty : L ≠ []) (dim : ∀ t ∈ L, t.dimension ≤ D),
    Fits D s (L.map liftTest) P →
    let F := pathsWithClock D P L nonempty dim
    let T := budget (max 2 D) k s
    F.colours.length ≤ T ∧ SmallFields T F := by
  obtain ⟨i,f⟩ := output_cost D
  obtain ⟨j,g⟩ := fields_cost D
  refine ⟨i+j,?_⟩
  intro s n L P ne dim h
  have r : ∀ t ∈ L.map liftTest, t.rank ≤ D := by
    intro t m
    obtain ⟨t,e,rfl⟩ := List.mem_map.mp m
    exact dim t e
  unfold pathsWithClock; dsimp only
  constructor
  · simp only [Family.rewriteTo,List.length_map]
    exact Nat.le_trans (f h r _) (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  apply SmallFields.rewrite
  intro c m
  exact (g h r _ c m).up (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
