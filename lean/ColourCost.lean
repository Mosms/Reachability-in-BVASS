import ColourCount
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def DeepLimit (D k : Nat) := ∀ {s n} {A : List (Atom n)} {P : Presburger n},
  Fits D s A P → ∀ L ∈ Charts.arith (guarded P A), ∀ {V l}, Shifts A L V l →
    ∀ (inc : Admits A V) (ps : Packs V A), select V A inc = .inr ps →
    (ps.deep V A).val.2.length ≤ budget 2 k s

theorem deep_limit (D : Nat) : ∃ k, DeepLimit D k := by
  obtain ⟨i,g⟩ := chart_stage D
  obtain ⟨j,h⟩ := deep_cost
  refine ⟨i+j,?_⟩
  intro s n A P a L m V l t inc ps e
  obtain ⟨_,base,per,v⟩ := (g a.graphs a.count a.arity a.formula).2 L m t
  obtain ⟨b,u,w,_⟩ := v _ ⟨inc,ps,e,rfl⟩
  unfold budget; rw [iterate_add]
  exact h inc e per base (Nat.le_trans a.count (grow ..)) (Nat.le_trans w u)

variable {A : List (Atom n)} {P : Presburger n}

theorem normal_colours (cost : ∀ {s n r} {A : List (Atom n)} {P : Presburger n}
    {B : List (Atom r)} {Q : Presburger r}, Fits D s A P → Exit A P B Q → Fits D (budget 2 a s) B Q)
    (deep : DeepLimit D j) (p : Fits D s A P) (ok : ∀ t ∈ A, Normal t)
    (rank : ∀ t ∈ A, t.rank ≤ m+2) (cap : charge a (counts (A.map Atom.rank) m) s ≤ u)
    (fuel k : Nat) (h : allDone fuel k A P) :
    (boundedAll fuel k A P h).colours.length ≤ allWork fuel k A P * budget 2 j u := by
  induction k generalizing n s with
  | zero => contradiction
  | succ k ih =>
    rw [boundedAll,allWork]
    apply node_colours
    intro L l V r path inc
    constructor
    · intro ps e
      have su := Nat.le_trans (grow ..) (Nat.le_trans (reserve ..) cap)
      exact Nat.le_trans (deep p L l path inc ps e) (mono (Nat.le_refl _) (Nat.le_refl _) su)
    intro z e c mem g
    apply prep_colours _ Trace.start
    intro n' l' B Q t f w
    have out : Exit A P B Q := ⟨ok,L,l,V,r,path,inc,z,e,c,mem,l',t⟩
    have v := cost p out
    have len : (B.map Atom.rank).length ≤ budget 2 a s := by rw [List.length_map]; exact v.count
    have lim := spend (out.group.falls rank) (by rw [size,size]) (Nat.le_refl _) (fits _ len)
    exact ih v f (out.group.limits rank) (Nat.le_trans lim cap) w

theorem bounded_colours (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ t ∈ A, t.rank ≤ R) → ∀ fuel l t (h : prepDone (allDone fuel l) t A P),
    (boundedPrep (boundedAll fuel l) t A P h).colours.length ≤ budget (max 2 R) k s := by
  obtain ⟨a,cost⟩ := exit_cost D
  obtain ⟨j,deep⟩ := deep_limit D
  obtain ⟨i,g⟩ := trace_fit D
  obtain ⟨q,w⟩ := path_calls D
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have b : Elementary id (fun s => budget 2 j s) := ⟨_,fun _ => Nat.le_refl _⟩
  obtain ⟨k,z⟩ := x.times b
  refine ⟨max q (i+a)+k,?_⟩
  intro s n R A P p rank fuel l t h
  let u := budget (max 2 R) (max q (i+a)) s
  have le : prepWork (allWork fuel l) t A P ≤ u :=
    Nat.le_trans (w p rank fuel l t) (mono (Nat.le_refl _) (Nat.le_max_left ..) (Nat.le_refl _))
  unfold budget; rw [iterate_add]
  apply Nat.le_trans _ (Nat.le_trans (z u) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ le)
  apply prep_colours _ Trace.start
  intro m k B Q path ok r
  have v := g p path
  have len : (B.map Atom.rank).length ≤ budget 2 i s := by rw [List.length_map]; exact v.count
  have cap : charge a (counts (B.map Atom.rank) (R-2)) (budget 2 i s) ≤ u := by
    have y := charge_bound a _ (fits (R-2) len)
    rw [size,show 2+(R-2) = max 2 R by omega] at y
    apply Nat.le_trans y
    apply Nat.le_trans _ (mono (Nat.le_refl _) (Nat.le_max_right ..) (Nat.le_refl _))
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  exact normal_colours cost deep v ok
    (fun a m => Nat.le_trans (path.steps.limits rank a m) (by omega)) cap fuel l r

theorem output_cost (D : Nat) : ∃ k, ∀ {s n R} {A : List (Atom n)} {P : Presburger n},
    Fits D s A P → (∀ t ∈ A, t.rank ≤ R) → ∀ h,
    (solveAt A P h).colours.length ≤ budget (max 2 R) k s := by
  obtain ⟨k,g⟩ := bounded_colours D
  exact ⟨k,fun p r _ => g p r _ _ _ _⟩
end AckermannBVASS.Joint.Effective.Geometric

