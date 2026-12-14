import Modulus
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def SmallFields (b : Nat) {X : Vec n → Prop} (F : Family X) := ∀ c ∈ F.colours, Fields b c

theorem Fields.mono {X Y : Vec n → Prop} {c : TailColour X} (h : Fields b c)
    (f : ∀ x, X x → Y x) : Fields b (c.mono f) := h

theorem norm_proj (x : Vec n) (f : Fin r → Fin n) : norm (project f x) ≤ norm x :=
  norm_upper _ (fun j => norm_covers _ (f j))

theorem Fields.project {X : Vec n → Prop} {c : TailColour X} (h : Fields b c)
    (f : Fin r → Fin n) : Fields b (c.project f) := by
  refine ⟨h.1,Nat.le_trans (norm_proj c.base f) h.2.1,?_,?_⟩
  · exact Nat.le_trans (Nat.le_of_eq (List.length_map _)) h.2.2.1
  intro p m
  obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
  exact Nat.le_trans (norm_proj p f) (h.2.2.2 _ t)

theorem SmallFields.rewrite {X Y : Vec n → Prop} {F : Family X}
    (eq : ∀ x, X x ↔ Y x) (h : SmallFields b F) : SmallFields b (F.rewriteTo eq) := by
  intro c m
  obtain ⟨a,g,rfl⟩ := List.mem_map.mp m
  exact h a g

theorem union_fields {X : Vec n → Prop} (L : List α) (Y : α → Vec n → Prop)
    (each : ∀ i ∈ L, Family (Y i)) (eq : ∀ x, X x ↔ ∃ i ∈ L, Y i x)
    (g : ∀ i, ∀ m : i ∈ L, SmallFields b (each i m)) : SmallFields b (union L Y each eq) := by
  apply SmallFields.rewrite
  intro c m
  obtain ⟨a,_,h⟩ := List.mem_flatMap.mp m
  obtain ⟨c,t,rfl⟩ := List.mem_map.mp h
  exact g _ a.property _ t

theorem replace_fields (P : Presburger n) (u v : List (Atom n)) (a : Atom n)
    (r : Reduction a P.holds)
    (each : ∀ c ∈ r.val, Family (solution ((P.rename c.free).and c.guard) (update u v c)))
    (g : ∀ i, ∀ m : i ∈ r.val, SmallFields b (each i m)) :
    SmallFields b (boundedReplace P u v a r each) := by
  cases r
  unfold boundedReplace
  apply union_fields
  intro c m
  apply SmallFields.rewrite
  intro a h
  obtain ⟨t,w,rfl⟩ := List.mem_map.mp h
  exact (g _ m t w).project _

variable {A : List (Atom n)} {P : Presburger n} {B : List (Atom r)} {Q : Presburger r}
    {d : Done} {next : Handler d}

theorem prep_fields (h : ∀ {m l} {C : List (Atom m)} {R : Presburger m}, Trace A P C R l →
    (∀ a ∈ C, Normal a) → ∀ u, SmallFields b (next C R u))
    (path : Trace A P B Q k) (t : Nat) (g : prepDone d t B Q) :
    SmallFields b (boundedPrep next t B Q g) := by
  induction t generalizing r k with
  | zero => contradiction
  | succ t ih =>
    rw [boundedPrep]
    dsimp only [id]
    split
    · rename_i z eq
      exact h path z.down _
    rename_i z eq
    obtain ⟨u,v,a,e,L,s⟩ := z
    subst B
    apply replace_fields
    intro c m
    exact ih (.next path eq _ m) _

def Palette (b : Nat) (A : List (Atom n)) (P : Presburger n) (next : Handler d) :=
  ∀ L ∈ Charts.arith (guarded P A), ∀ {V l}, Shifts A L V l → ∀ inc : Admits A V,
  (∀ ps, select V A inc = .inr ps → ∀ c ∈ (ps.deep V A).val.2, Fields b c) ∧
  ∀ z, select V A inc = .inl z → ∀ c ∈ z.lower.val, ∀ h,
    SmallFields b (next (update z.before z.after c) (newFormula V c) h)

theorem chart_fields (h : Palette b A P next)
    {L V : LinearChart n} (m : L ∈ Charts.arith (guarded P A))
    (t : Shifts A L V l) (inc : Admits A V) (g : chartDone d A V inc) :
    SmallFields b (boundedChart next V A inc g) := by
  rw [boundedChart]
  split
  · rename_i z eq
    have u := (h L m t inc).2 z eq
    obtain ⟨x,y,a,e,r⟩ := z
    subst A
    apply SmallFields.rewrite
    apply replace_fields
    exact fun i j => u _ j _
  rename_i ps eq
  intro c r
  rcases List.mem_append.mp r with r|r
  · exact (h L m t inc).1 ps eq _ r
  obtain ⟨c,w,rfl⟩ := List.mem_map.mp r
  simp only [union,Family.rewriteTo,Family.union,List.mem_map,List.mem_flatMap] at w
  obtain ⟨_,⟨U,_,_,j,rfl⟩,rfl⟩ := w
  exact chart_fields h m (ShiftsTail t ⟨inc,ps,eq,rfl⟩ U.property) _ _ _ j
termination_by V.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ U.property).1

theorem node_fields (h : Palette b A P next) (g : nodeDone d A P) :
    SmallFields b (boundedNode next P A g) := by
  unfold boundedNode
  apply union_fields
  intro y m
  exact chart_fields h m .stop _ _
end AckermannBVASS.Joint.Effective.Geometric
