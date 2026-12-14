import PlaneScheme
import Reduction
namespace AckermannBVASS.Flat
variable (V : OrdinaryVASS d) (f : Fin 2 → Fin d)

def pad : OrdinaryVASS 2 :=
  ⟨V.states,V.edges.map (fun a => ⟨a.source,a.target,a.update ∘ f⟩)⟩

theorem raisePath {p q : Fin V.states} {x y : Vec d} (h : Path V.graph p x q y) :
    Path (pad V f).graph p (project f x) q (project f y) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih =>
    obtain ⟨a,m,u⟩ := OrdinaryVASS.step_iff.mp e
    refine .cons (OrdinaryVASS.step_iff.mpr ⟨a ∘ f,List.mem_map.mpr ⟨_,m,rfl⟩,?_⟩) ih
    intro j
    simpa [project,zero,sumList] using u (f j)

theorem lowerPath (g : Fin d → Fin 2) (e : ∀ i, f (g i) = i)
    {p q : Fin V.states} {x y : Vec 2} (h : Path (pad V f).graph p x q y) :
    Path V.graph p (project g x) q (project g y) := by
  induction h with
  | nil => exact .nil
  | cons edge _ ih =>
    obtain ⟨a,m,u⟩ := OrdinaryVASS.step_iff.mp edge
    obtain ⟨⟨i,j,v⟩,mem,eq⟩ := List.mem_map.mp m
    obtain ⟨rfl,rfl,rfl⟩ := Edge.mk.inj eq
    refine .cons (OrdinaryVASS.step_iff.mpr ⟨v,mem,?_⟩) ih
    intro l
    simpa [project,zero,sumList,e] using u (g l)

def formula (V : OrdinaryVASS 2) (p q : Fin V.states) (i o : Fin 2 → Fin n) :=
  Scheme.eliminate ⟨2,V,p,q,i,o⟩ (limit V)

theorem formula_spec (V : OrdinaryVASS 2) (p q : Fin V.states) (i o : Fin 2 → Fin n) (x : Vec n) :
    (formula V p q i o).holds x ↔ Path V.graph p (project i x) q (project o x) :=
  Scheme.eliminate_spec ⟨2,V,p,q,i,o⟩ _ (complete V) x

def first : Fin 2 → Fin 1 := fun _ => 0
theorem one (V : OrdinaryVASS 1) (p q : Fin V.states) (i o : Fin 1 → Fin n) (x : Vec n) :
    (formula (pad V first) p q (i ∘ first) (o ∘ first)).holds x ↔
      Path V.graph p (project i x) q (project o x) := by
  apply (formula_spec (pad V first) p q (i ∘ first) (o ∘ first) x).trans
  refine ⟨fun h => ?_,raisePath V first⟩
  have h' := lowerPath V first (fun _ => 0) (fun j => by omega) h
  have eq (u : Fin 1 → Fin n) :
      project (fun _ : Fin 1 => (0 : Fin 2)) (project (u ∘ first) x) = project u x := by
    funext j; rw [show j = 0 by omega]; rfl
  rwa [eq,eq] at h'
end AckermannBVASS.Flat
