import SelectSize
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme
structure Fits (D s : Nat) (A : List (Atom n)) (P : Presburger n) : Prop where
  graphs : Initial D s A
  count : A.length ≤ s
  arity : n ≤ s
  dim : D ≤ s
  formula : Sized s P

variable {A : List (Atom n)} {P : Presburger n} {B : List (Atom r)} {Q : Presburger r}

theorem Fits.up (g : Fits D s A P) (e : s ≤ t) : Fits D t A P :=
  ⟨fun a m => ⟨(g.graphs a m).1,Nat.le_trans (g.graphs a m).2 e⟩,Nat.le_trans g.count e,
    Nat.le_trans g.arity e,Nat.le_trans g.dim e,g.formula.up e⟩

theorem trace_fit (D : Nat) : ∃ j, ∀ {n s r l} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Fits D s A P → Trace A P B Q l →
    Fits D (budget 2 j s) B Q := by
  obtain ⟨j,h⟩ := trace_cost D
  refine ⟨j,?_⟩
  intro n s r l A P B Q a t
  obtain ⟨g,_,b,c,d⟩ := (h a.graphs a.count a.arity a.formula).2 t
  exact ⟨g,c,b,Nat.le_trans a.dim (grow ..),d⟩

def newFormula (V : LinearChart n) {a : Atom n} (c : Case a) :=
  ((inChart V).rename c.free).and c.guard

theorem replace_fit (V : LinearChart n) (z : Split V A) (c : Case z.item)
    (m : c ∈ z.lower.val) (a : Fits D s A P) (base : norm V.1 ≤ s) (per : FitsInput A V.2 s)
    (g : SplitSize D u s z.lower.val) :
    Fits D (s*2+1+s+1+s+s+1) (update z.before z.after c) (newFormula V c) := by
  obtain ⟨i,b⟩ := g.1.2 c m
  obtain ⟨e,l,h⟩ := g.2 c m
  have ar := a.arity
  have count := a.count
  have d := a.dim
  refine ⟨?_,?_,by omega,by omega,(((inChart_size per base).rename i).join b).up (by omega)⟩
  · have w := a.graphs
    rw [z.eq] at w
    intro t r
    suffices k : t.test.dimension ≤ D ∧ PlaneRank.size t.test.vass ≤ s from
      ⟨k.1,Nat.le_trans k.2 (by omega)⟩
    rcases List.mem_append.mp r with r|r
    · rcases List.mem_append.mp r with r|r
      · obtain ⟨t,m,rfl⟩ := List.mem_map.mp r
        exact w t (List.mem_append_left _ m)
      exact h _ r
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp r
    exact w t (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  rw [z.eq] at count
  simp only [update,List.length_append,List.length_cons,List.length_map] at count ⊢
  omega

def Exit (A : List (Atom n)) (P : Presburger n) (B : List (Atom r)) (Q : Presburger r) :=
  (∀ a ∈ A, Normal a) ∧ ∃ L ∈ Charts.arith (guarded P A), ∃ V l, Shifts A L V l ∧
    ∃ (inc : Admits A V) (z : Split V A), select V A inc = .inl z ∧
      ∃ c ∈ z.lower.val, ∃ m, Trace (update z.before z.after c) (newFormula V c) B Q m

theorem Steps.normalize (t : Steps A B l) : Normalize A B := by
  induction t with
  | stop => exact .stop
  | more e c m _ ih => exact .more e c m ih

theorem Exit.group (e : Exit A P B Q) : Group A B := by
  obtain ⟨a,_,_,V,_,_,inc,z,u,c,m,_,t⟩ := e
  exact ⟨a,V,inc,z,u,c,m,t.steps.normalize⟩

theorem exit_cost (D : Nat) : ∃ k, ∀ {s n r} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Fits D s A P → Exit A P B Q →
    Fits D (budget 2 k s) B Q := by
  obtain ⟨i,g⟩ := chart_stage D
  obtain ⟨j,h⟩ := select_size
  obtain ⟨k,w⟩ := trace_fit D
  have x : Elementary id (fun s => budget 2 (i+j) s) := ⟨_,fun _ => Nat.le_refl _⟩
  have cost : Elementary id (fun s => let u := budget 2 (i+j) s; u*2+1+u+1+u+u+1) := by
    dsimp only; elem_nat
  obtain ⟨b,f⟩ := cost
  refine ⟨b+k,?_⟩
  intro s n r A P B Q a e
  obtain ⟨ok,L,m,V,l,t,inc,z,u,c,y,_,r⟩ := e
  obtain ⟨_,base,per,_⟩ := (g a.graphs a.count a.arity a.formula).2 L m t
  have v := a.up (grow 2 i s)
  have p := h ok inc u v.graphs v.dim base
  have le := grow 2 j (budget 2 i s)
  have fit : FitsInput A V.2 (budget 2 j (budget 2 i s)) :=
    ⟨fun t m => Nat.le_trans (per.graphs t m) le,Nat.le_trans per.length le,
      fun t m => Nat.le_trans (per.periods t m) le⟩
  have step := replace_fit V z c y (v.up le) (Nat.le_trans base le) fit p
  have lim := f s
  dsimp only at lim
  unfold budget at lim ⊢
  rw [iterate_add] at lim ⊢
  exact w (step.up lim) r
end AckermannBVASS.Joint.Effective.Geometric
