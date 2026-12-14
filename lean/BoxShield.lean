import BoxLayer
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}

open Rank Scheme
structure Shield (D s B : Nat) : Prop where
  cap : s ≤ B
  ground : ∀ {d} {F : Form D d} {x : Vec d}, d ≤ s → Width s F → norm x ≤ s →
    F.atVec x → Cut B B F x
  solid : ∀ {d} {F : Form D d}, d ≤ s → Width s F →
    Solid (Family.solver (Scheme.paths (clockPaths D))) B F

theorem shield_cost (hd : 2 ≤ D) :
    ∃ k, ∀ {s B}, D ≤ s → budget (2*D-2) k s ≤ B → Shield D s B := by
  obtain ⟨i,h⟩ := solid_budget hd (via_limit D)
  obtain ⟨j,g⟩ := formula_cut_of_sat hd
  refine ⟨i+j,?_⟩
  intro s B l u
  have e : budget (2*D-2) j s ≤ B :=
    Nat.le_trans (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)) u
  exact ⟨Nat.le_trans (LinearBVASS.grow ..) u,fun a w b m => (g w l a b m).up e e,
    fun a w => h l a w (Nat.le_trans (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)) u)⟩

theorem Shield.down (h : Shield D t B) (l : s ≤ t) : Shield D s B :=
  ⟨Nat.le_trans l h.cap,fun a w b m => h.ground (Nat.le_trans a l) (w.up l) (Nat.le_trans b l) m,
    fun a w => h.solid (Nat.le_trans a l) (w.up l)⟩

theorem Shield.ready (h : Shield D s B) (a : UnaryRows s L) (l : d ≤ s) :
    ReadyRows (Family.solver (Scheme.paths (clockPaths D))) B L :=
  fun t m => h.solid l (a.label t m)

theorem compile_safe (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q m B} {T : Table D d q} {Z : Fin q → Vec d → Prop}
      {C : Rank.Palette (grammar (system T) Z) m} {A : Sets D d q},
      TableSize s T → (∀ p, Width s (A p)) → m ≤ s → (∀ j, norm (C j).base ≤ s) →
      ∀ (le : d ≤ D) {P}, ClosedAt B T P → Safe B P A →
      (∀ p x, (A p).atVec x ↔ Z p x) → Shield D (budget D k s) B →
      Safe B P (Rows.compile (Family.solver (Scheme.paths (clockPaths D))) le T A C) := by
  obtain ⟨k,w⟩ := unary_width (via_limit D)
  rw [Nat.max_eq_right hd] at w
  obtain ⟨j,u⟩ := prep_elem
  have cost : ∀ s, preprocessing s ≤ budget D j s := fun s =>
    Nat.le_trans (u s) (mono hd (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨k+j+j,?_⟩
  intro s d q m B T Z C A a v ms bs le P h g spec sh
  let U := budget D k s
  let V := budget D (k+j) s
  have su : s ≤ U := LinearBVASS.grow ..
  have uv : preprocessing U ≤ V := Nat.le_trans (cost U) (subsequent _ (Nat.le_refl _))
  have sv : s ≤ V := LinearBVASS.grow ..
  have shv := sh.down (Nat.le_trans (cost V) (subsequent _ (Nat.le_refl V)))
  have limit : Shield D V B := shv.down (by unfold preprocessing; omega)
  have large : V ≤ extensionSize V := by unfold extensionSize; omega
  have ext : Shield D (extensionSize V) B := shv.down (by unfold preprocessing; omega)
  let solve := Family.solver (d := d) (Scheme.paths (clockPaths D))
  let I := applyTo (Unary.compile solve (Rows.singles T) le) (Rows.seed T A)
  have init : ∀ z, Width V (I z) := by
    intro z
    apply Width.up (apply_width (w (table_rows a).1 le a.ambient a.states)
      (seed_width (a.up su) (fun t => (v t).up su)) z)
    have := Nat.le_trans a.states su
    have := Nat.le_trans a.dim su
    have pc : postCost d ≤ postCost U := by unfold postCost mergeSize; width_mono
    change q+(leafWidth U+U+postCost d) ≤ V
    unfold preprocessing at uv; omega
  have i : Safe B P I := h.first g ((limit.down sv).ready (table_rows a).1 a.dim) le
  have ds := Nat.le_trans a.dim sv
  have base (z : Fin m) : P (C z).state (C z).base := by
    apply i
    apply limit.ground ds (init _) (Nat.le_trans (bs z) sv)
    exact (Rows.initial T Z solve le A spec _ _).mpr (C z).valid
  have u : UnaryRows (extensionSize V) (frozenRows T C) := by
    apply side_size (a.up sv) _ (Nat.le_trans ms sv)
    intro z
    apply Width.up (point_size _ (bs z))
    have := a.ambient
    have := a.dim
    unfold preprocessing at uv; omega
  apply h.layers _ i (h.next i (ext.ready (extension_size (a.up sv) init) (Nat.le_trans ds large)) le)
  refine Respects.compile ?_ (ext.ready u (Nat.le_trans ds large)) le
  unfold frozenRows
  refine h.extend ?_
  intro z x t
  obtain rfl := (point_spec ..).mp t.sound
  exact base z

end AckermannBVASS.ClockTM
