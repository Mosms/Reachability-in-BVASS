import BoxCache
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

theorem backed_cached (sf : Safe B P out.failure) (h : Listed P out.entries)
    (eq : restrictList sel out.entries = out.marks) : Backed B P solve out :=
  backed_of_cached sf h fun _ m e => cache_miss e (eq.symm ▸ (List.mem_filter.mp m).1)

theorem backed_empty (D : Nat) :
    ∃ k, ∀ {s d q B} {T : Table D d q}, TableSize s T → ∀ (sel : Fin 0 → Fin d) (b : Vec 0)
      {P}, ClosedAt B T P → Shield D (budget (max 2 D) k s) B →
      let solve := Family.solver (d := d) (Scheme.paths (clockPaths D))
      Backed B P solve (Siblings.empty solve sel T b) := by
  obtain ⟨i,f⟩ := empty_entries (via_limit D)
  obtain ⟨j,g⟩ := bounded_size
  refine ⟨i+j,?_⟩
  intro s d q B T a sel b P h sh solve
  apply backed_cached _ _ rfl
  · intro p x t
    obtain ⟨_,m,_⟩ := Cut.union t; contradiction
  apply Safe.sampled (A := Store.bounded T) (h.height _) solve sh (Nat.le_trans a.dim (LinearBVASS.grow ..))
  · exact fun z => (g a z).up (mono (Nat.le_max_left ..) (Nat.le_add_left ..) (Nat.le_refl _))
  exact fun z m => Nat.le_trans (f a sel b z m)
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))

theorem safe_errors {E F : Sets D d q} (v : Safe B P E) (u : Safe B P F) :
    Safe B P (errors solve sel T b H F E M') := by
  intro p x t
  obtain ⟨i,_,m⟩ := t.union
  cases i with
  | true => exact v _ _ m
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at m
    obtain ⟨z,_,g⟩ := m.union
    exact u.fibre g

theorem backed_sep (D : Nat) :
    ∃ k, ∀ {s d q n m B} {T : Table D d q} {H : Fin m → Effect d} {a : Fin q → Effect d}
      {sel : Fin n → Fin d} {Y M b} (saved : Saved sel T M) (r : Siblings.Ready sel T b H a Y M)
      (F : Sets D d q),
      let solve := Family.solver (d := d) (Scheme.paths (clockPaths D))
      let l := Siblings.bound solve sel T b H a M
      ∀ (spec : ∀ p x, Siblings.inside sel l x → ((F p).atVec x ↔ Reach (system T) p x)),
      TableSize s T → n ≤ s → l ≤ s → (∀ p, Width s (F p)) →
      ∀ {P}, Safe B P (previous Y) → Listed P saved.entries → Safe B P F →
      Shield D (budget (max 2 D) k s) B → Backed B P solve (noDirection solve saved r F spec) := by
  obtain ⟨i,f⟩ := lifts_cost (via_limit D)
  refine ⟨i,?_⟩
  intro s d q n m B T H a sel Y M b saved r F solve l spec ht ns ls hf P v u g sh
  have eq : restrictList sel (noDirection solve saved r F spec).entries =
      (noDirection solve saved r F spec).marks := by
    change restrictList sel (lifts sel l F solve ++ saved.entries) = augment solve sel l F M
    rw [restrictList,List.map_append]
    exact congrArg (marks sel l F solve ++ ·) saved.spec
  apply backed_cached _ _ eq
  · exact safe_errors v g
  intro z mem
  change z ∈ lifts sel l F solve ++ saved.entries at mem
  rcases List.mem_append.mp mem with a|a
  · have sb : s ≤ budget (max 2 D) i s := LinearBVASS.grow ..
    exact g.sampled solve sh (Nat.le_trans ht.dim sb) (fun p => (hf p).up sb)
      (f sel ht.ambient ht.dim ns ls hf) z a
  exact u z a

end AckermannBVASS.ClockTM
