import CallCount
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme

def Local (D a : Nat) := ∀ {n s} {A : List (Atom n)} {P : Presburger n},
  Fits D s A P → (∀ t ∈ A, Normal t) →
  let y := budget 2 a s
  s < y ∧ ∀ (next : Cost) (b fuel : Nat),
    (∀ {r} {B : List (Atom r)} {Q : Presburger r}, Exit A P B Q → Fits D y B Q →
      (∀ t ∈ B, Normal t) → next B Q ≤ b) →
    nodeWork (prepWork next fuel) A P ≤ y*(1+b)

theorem factor (f u v b : Nat) :
    1+f*(1+u*(v*(1+b))) ≤ (1+f*(1+u*v))*(1+b) := by
  rw [Nat.add_mul 1 (f*_ ),Nat.mul_assoc f,Nat.add_mul 1 (u*v),Nat.mul_assoc u]
  exact Nat.add_le_add (by simp) (Nat.mul_le_mul_left _ (Nat.add_le_add_right (by simp) _))

theorem local_cost (D : Nat) : ∃ a, Local D a := by
  obtain ⟨i,g⟩ := chart_stage D
  obtain ⟨j,h⟩ := select_size
  obtain ⟨k,w⟩ := scan_tree_cost D
  obtain ⟨r,z⟩ := forest_cost D
  obtain ⟨o,ex⟩ := exit_cost D
  let S := fun s => let u := budget 2 (i+j) s; u*2+1+u+1+u+u+1
  have x : Elementary id (fun s => budget 2 (i+j) s) := ⟨_,fun _ => Nat.le_refl _⟩
  have cost : Elementary id S := by unfold S; dsimp only; elem_nat
  have y : Elementary id (fun s => budget 2 k (S s)) :=
    Elementary.compose (p := S) (u := id) (v := budget 2 k) ⟨k,fun _ => Nat.le_refl _⟩ cost
  have f : Elementary id (fun s => budget 2 r s) := ⟨_,fun _ => Nat.le_refl _⟩
  have q : Elementary id (fun s => budget 2 o s) := ⟨_,fun _ => Nat.le_refl _⟩
  have b : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have e : Elementary id (fun s => s+1+budget 2 o s+
      (1+budget 2 r s*(1+budget 2 (i+j) s*budget 2 k (S s)))) := by elem_nat
  obtain ⟨a,lim⟩ := e
  refine ⟨a,?_⟩
  intro n s A P p ok
  dsimp only
  have le := lim s
  dsimp only [id] at le
  refine ⟨by omega,?_⟩
  intro next b fuel ih
  have bound : EdgeCost (prepWork next fuel) A P (budget 2 (i+j) s) (budget 2 k (S s)*(1+b)) := by
    intro L m V l t inc split sel
    obtain ⟨_,base,per,_⟩ := (g p.graphs p.count p.arity p.formula).2 L m t
    have v := p.up (grow 2 i s)
    have u := h ok inc sel v.graphs v.dim base
    have eq : budget 2 (i+j) s = budget 2 j (budget 2 i s) := by unfold budget; rw [iterate_add]
    refine ⟨by rw [eq]; exact u.1.1,?_⟩
    intro c mem
    have grow' := grow 2 j (budget 2 i s)
    have fit : FitsInput A V.2 (budget 2 j (budget 2 i s)) :=
      ⟨fun t m => Nat.le_trans (per.graphs t m) grow',Nat.le_trans per.length grow',
        fun t m => Nat.le_trans (per.periods t m) grow'⟩
    have step : Fits D (S s) (update split.before split.after c) (newFormula V c) := by
      unfold S; rw [eq]
      exact replace_fit V split c mem (v.up grow') (Nat.le_trans base grow') fit u
    have visits := (w step.graphs step.count step.arity step.formula).1 fuel
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ visits)
    apply prep_bound next fuel (.start)
    intro d l B Q path normal
    have out : Exit A P B Q := ⟨ok,L,m,V,_,t,inc,split,sel,c,mem,l,path⟩
    exact ih out ((ex p out).up (by omega)) normal
  have len := z p.graphs p.count p.arity p.formula Trace.start
  apply Nat.le_trans (node_bound bound)
  apply Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) 1)
  exact Nat.le_trans (factor ..) (Nat.mul_le_mul_right _ (by omega))
end AckermannBVASS.Joint.Effective.Geometric

