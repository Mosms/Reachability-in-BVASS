import BoxFinish
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}

open Rank Marks
theorem catalogue_safe (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q M} {T : Table D d q} {R : Catalogue T},
      TableSize s T → RaySize s R → ∀ (le : d ≤ D) (bin : Binary (system T)) {P},
      ClosedAt M T P → Safe M P R.boundary → Shield D (budget D k s) M →
      Safe M P ((Reindex.finish (Family.solver (Scheme.paths (clockPaths D))) le T bin (Batch.split (Marks.interior R))).form) := by
  have x : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  obtain ⟨a,f⟩ := (LinearBVASS.fixed 2).plus (max_width.plus x)
  obtain ⟨k,g⟩ := finish_safe hd
  refine ⟨a+k,?_⟩
  intro s d q M T R ht hr le bin P cl safe sh
  let B := budget D a s
  have sb : s ≤ B := LinearBVASS.grow ..
  have g₀ : 2+(maxWidth s+s) ≤ B := Nat.le_trans (f s)
    (mono hd (Nat.le_refl _) (Nat.le_refl _))
  refine g (ht.up sb) ?_ le bin cl ?_ (sh.down (subsequent k (Nat.le_refl B)))
  case refine_2 =>
    intro z x t
    obtain ⟨f,l,u⟩ := Cut.union (show Cut M M (Batch.zone T R.H R.boundary z) x from t)
    rcases List.mem_cons.mp l with rfl|l
    · exact cl.height _ _ _ u
    obtain rfl := List.mem_singleton.mp l
    exact safe _ _ u
  constructor
  · intro z
    change Width B (Batch.zone T R.H R.boundary z)
    apply Width.up _ g₀
    apply Width.union [Height.roots T R.H z,R.boundary z] id
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact (roots_size ht hr.height z).up (Nat.le_add_right ..)
    obtain rfl := List.mem_singleton.mp m
    exact (hr.border z).up (Nat.le_add_left ..)
  · simp only [Batch.split,Marks.interior,List.length_map]
    exact Nat.le_trans hr.entries.count sb
  intro y m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mc
  have he := hr.entries.fields e me
  exact ⟨Nat.le_trans he.1 sb,Nat.le_trans he.2 sb⟩


end AckermannBVASS.ClockTM

