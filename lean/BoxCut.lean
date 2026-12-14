import BoxFormula
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}


open Siblings
def PathBound (D s B M : Nat) :=
  ∀ {d} (V : OrdinaryVASS d), d ≤ D → PlaneRank.size V ≤ s →
    ∀ {p q : Fin V.states} {x y : Vec d}, norm x ≤ B → norm y ≤ B →
      Path V.graph p x q y → Inside M V.graph p x q y

def openClause (c : Disjunct d) (le : ∀ t ∈ c.tests, t.dimension ≤ D) :
    Form D c.variables :=
  ⟨[⟨c.variables,id,c.filter,c.tests⟩],by
    intro a m
    obtain rfl := List.mem_singleton.mp m
    exact le⟩

theorem open_small (c : Disjunct d) (le : ∀ t ∈ c.tests, t.dimension ≤ D)
    (h : ClauseSize D s c) : Width s (openClause c le) := by
  refine ⟨Nat.one_le_two_pow,?_⟩
  intro a m
  obtain rfl := List.mem_singleton.mp m
  exact h

theorem open_spec (c : Disjunct d) (le : ∀ t ∈ c.tests, t.dimension ≤ D) (y : Vec c.variables) :
    (openClause c le).atVec y ↔ c.filter.holds y ∧ ∀ t ∈ c.tests, t.holds y := by
  constructor
  · rintro ⟨a,m,z,e,k⟩
    obtain rfl := List.mem_singleton.mp m
    have eq : y = z := funext e
    subst y; exact k
  exact fun g => ⟨_,List.mem_cons_self,y,fun _ => rfl,g⟩

theorem cut_bound (hd : 2 ≤ D) :
    ∃ k, ∀ {s d M} {F : Form D d} {x : Vec d},
      Width s F → d ≤ s → norm x ≤ s → F.atVec x →
      PathBound D s (budget D k s) M → Cut (budget D k s) M F x := by
  obtain ⟨i,u⟩ := witness_cost (direct D)
  rw [Nat.max_eq_right hd] at u
  obtain ⟨j,g⟩ := (LinearBVASS.fixed 2).power fibre_elem
  refine ⟨j+i,?_⟩
  rintro s d M F x h ds nx ⟨c,m,y,e,v⟩ paths
  have a := h.clauses c m
  let G := openClause c (F.dim c m)
  let H := fibre c.free G x
  have hit : H.atVec y := (fibre_spec ..).mpr ⟨(open_spec ..).mpr v,(funext e).symm⟩
  have sz := fibre_size c.free a.dim a.arity ds (open_small c (F.dim c m) a) x nx
  let solve := Family.solver (d := c.variables) (pathsWithClock D)
  obtain ⟨z,r⟩ := Option.isSome_iff_exists.mp ((Height.witness_spec solve H).mpr ⟨_,hit⟩)
  have small : norm z ≤ budget D (j+i) s := by
    apply Nat.le_trans (u sz.size r)
    unfold budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans (g s) (mono hd (Nat.le_refl _) (Nat.le_refl _)))
  obtain ⟨w,b⟩ := (fibre_spec ..).mp (Height.witness_sound _ _ r)
  obtain ⟨p,t⟩ := (open_spec ..).mp w
  refine ⟨c,m,z,small,b.symm,p,?_⟩
  intro f l
  have o := a.graphs _ (List.mem_map.mpr ⟨f,l,rfl⟩)
  exact paths f.vass (F.dim c m f l) o.2 (project_small f.input small)
    (project_small f.output small) (t f l)

end AckermannBVASS.ClockTM

