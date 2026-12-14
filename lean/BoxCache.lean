import BoxStore
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}
variable {K : Fin m → Store.Key q n} {sel : Fin n → Fin d}
open Siblings Inventory
variable {b : Vec n} {out : Output sel T b}

structure Backed (B : Nat) (P : Fin q → Vec d → Prop) (solve : Unary.Solver D d)
    (out : Output sel T b) : Prop where
  failure : Safe B P out.failure
  reps : Listed P (out.lifts solve)

theorem Safe.fibre (g : Safe B P A) (h : Cut B B (Siblings.fibre sel (A p) b) x) : P p x := by
  obtain ⟨y,z,⟨u,_⟩,_,rfl⟩ := h.join
  rw [show project (Fin.castAdd n) (pack y z) = y from funext fun _ => pack_l ..]
  exact g _ _ u

theorem Safe.sampled (g : Safe B P A) (solve : Unary.Solver D d)
    (a : Shield D s B) (l : d ≤ s) (w : ∀ p, Width s (A p))
    (size : ∀ z ∈ lifts sel H A solve, norm z.2 ≤ s) :
    Listed P (lifts sel H A solve) :=
  fun z m => g _ _ (a.ground l (w _) (size z m) (lift_sound _ _ _ _ m).1)

theorem Backed.history {L : List (Child sel T b)} (ok : ∀ c ∈ L, Backed B P solve c.data) :
    Safe B P (previous (past solve L)) ∧ Listed P (saved solve L).entries := by
  constructor
  · intro p x t
    obtain ⟨z,m,h⟩ := t.union
    obtain ⟨c,k,rfl⟩ := List.mem_map.mp m
    exact (ok c k).failure _ _ h
  intro z m
  obtain ⟨c,k,e⟩ := List.mem_flatMap.mp m
  exact (ok c k).reps _ e

theorem backed_of_cached (sf : Safe B P out.failure) (h : Listed P out.entries)
    (m : ∀ z ∈ minimal out.marks, cached sel out.entries z ≠ none) :
    Backed B P solve out := by
  refine ⟨sf,?_⟩
  intro u l
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp l
  change P z.val.1 (out.retrieve solve z).val
  rw [Output.retrieve]
  split
  · next w e =>
      obtain ⟨k,t,_⟩ := cache_hit e
      change P z.val.1 w.2
      rw [← t]; exact h _ k
  exact False.elim (m _ z.property (by assumption))

theorem backed_of_short (sf : Safe B P out.failure) (h : Listed P out.entries)
    (a : ClosedAt B T P) (sz : TableSize s (withLeaves T out.entries))
    (m : BoundedLifts sel (withLeaves T out.entries) out.marks s)
    (l : ∀ u ∈ out.lifts solve, norm u.2 ≤ s) (sh : Shield D (s+maxWidth s) B) :
    Backed B P solve out := by
  refine ⟨sf,?_⟩
  intro u v
  have uv := l u v
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp v
  change norm (out.retrieve solve z).val ≤ s at uv
  change P z.val.1 (out.retrieve solve z).val
  rw [Output.retrieve] at uv ⊢
  split at uv
  · next w e =>
      skip
      obtain ⟨k,t,_⟩ := cache_hit e
      change P z.val.1 w.2
      rw [← t]; exact h _ k
  next e =>
    obtain ⟨x,r,_,eq⟩ := m _ (List.mem_filter.mp z.property).1
    have pr : projection sel (withLeaves T out.entries) z.val.1 z.val.2 := by
      obtain ⟨w,rw,vw,_⟩ := r
      exact ⟨x,⟨w,rw,vw⟩,eq⟩
    obtain ⟨i,le,y⟩ := first_lift solve pr ⟨x,r,eq⟩
    have t := (fibre_spec ..).mp (Height.witness_sound _ _ y)
    apply (a.leaves h).height i
    exact sh.ground (Nat.le_trans sz.dim (Nat.le_add_right ..))
      ((roots_size sz le _).up (Nat.le_add_left ..)) (Nat.le_trans uv (Nat.le_add_right ..)) t.1

end AckermannBVASS.ClockTM
