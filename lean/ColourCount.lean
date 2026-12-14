import DeepCount
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

theorem union_length {X : Vec n → Prop} (L : List α) (Y : α → Vec n → Prop)
    (each : ∀ i ∈ L, Family (Y i)) (eq : ∀ x, X x ↔ ∃ i ∈ L, Y i x) :
    (union L Y each eq).colours.length =
      (L.attach.map fun i => (each i.val i.property).colours.length).sum := by
  simp only [union,Family.union,Family.rewriteTo,List.length_map,List.length_flatMap]

theorem replace_length (P : Presburger n) (u v : List (Atom n)) (a : Atom n)
    (r : Reduction a P.holds)
    (each : ∀ c ∈ r.val, Family (solution ((P.rename c.free).and c.guard) (update u v c))) :
    (boundedReplace P u v a r each).colours.length =
      (r.val.attach.map fun i => (each i.val i.property).colours.length).sum := by
  cases r
  simp only [boundedReplace,union_length,Family.rewriteTo,Family.projectTo,List.length_map]

theorem attach_weight (L : List α) (f : {a // a ∈ L} → Nat) (g : α → Nat)
    (h : ∀ a, f a ≤ g a.val * b) :
    (L.attach.map f).sum ≤ (L.map g).sum*b := by
  rw [← List.attach_map_val (l := L) (f := g)]
  exact weighted _ _ _ (fun i _ => h i)

variable {A : List (Atom n)} {P : Presburger n} {B : List (Atom r)} {Q : Presburger r}
    {d : Done} {next : Handler d} {w : Cost}

theorem prep_colours (h : ∀ {m l} {C : List (Atom m)} {R : Presburger m}, Trace A P C R l →
    (∀ a ∈ C, Normal a) → ∀ u, (next C R u).colours.length ≤ w C R*b)
    (path : Trace A P B Q k) (t : Nat) (g : prepDone d t B Q) :
    (boundedPrep next t B Q g).colours.length ≤ prepWork w t B Q*b := by
  induction t generalizing r k with
  | zero => contradiction
  | succ t ih =>
    rw [boundedPrep,prepWork]
    split
    · rename_i z eq
      simp only [eq]
      exact Nat.le_trans (h path z.down _) (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    rename_i z eq
    obtain ⟨u,v,a,e,L,s⟩ := z
    subst B
    simp only [eq,id,boundedReplace,union_length,Family.rewriteTo,Family.projectTo,List.length_map]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    apply attach_weight
    intro y
    exact ih (.next path eq _ y.property) _

def Paint (b : Nat) (A : List (Atom n)) (P : Presburger n) (next : Handler d) (w : Cost) :=
  ∀ L ∈ Charts.arith (guarded P A), ∀ {V l}, Shifts A L V l → ∀ inc : Admits A V,
  (∀ ps, select V A inc = .inr ps → (ps.deep V A).val.2.length ≤ b) ∧
  ∀ z, select V A inc = .inl z → ∀ c ∈ z.lower.val, ∀ h,
    (next (update z.before z.after c) (newFormula V c) h).colours.length ≤
      w (update z.before z.after c) (newFormula V c)*b

theorem chart_colours (h : Paint b A P next w)
    {L V : LinearChart n} (m : L ∈ Charts.arith (guarded P A))
    (t : Shifts A L V l) (inc : Admits A V) (g : chartDone d A V inc) :
    (boundedChart next V A inc g).colours.length ≤ chartWork w A V inc*b := by
  rw [boundedChart,chartWork]
  split
  · rename_i z eq
    have u := (h L m t inc).2 z eq
    obtain ⟨x,y,a,e,r⟩ := z
    subst A
    simp only [eq,boundedReplace,union_length,Family.rewriteTo,Family.projectTo,List.length_map]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
    apply attach_weight
    intro j
    exact u _ j.property _
  rename_i ps eq
  simp only [eq,List.length_append,List.length_map,union_length,Nat.add_mul,Nat.one_mul]
  apply Nat.add_le_add ((h L m t inc).1 ps eq)
  apply weighted
  intro j _
  exact chart_colours h m (ShiftsTail t ⟨inc,ps,eq,rfl⟩ j.property) _ _
termination_by V.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ j.property).1

theorem node_colours (h : Paint b A P next w) (g : nodeDone d A P) :
    (boundedNode next P A g).colours.length ≤ nodeWork w A P*b := by
  unfold boundedNode nodeWork
  rw [union_length]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_add_left ..))
  apply weighted
  intro y _
  exact chart_colours h y.property .stop _ _
end AckermannBVASS.Joint.Effective.Geometric
