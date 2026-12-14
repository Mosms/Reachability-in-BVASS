import BoxRelation
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}

def Solid (solve : Unary.Solver D d) (B : Nat) (A : Form D d) :=
  ∀ c ∈ (solve A).colours, Cut B B A c.base

theorem solid_budget {paths : Family.Paths D} (hd : 2 ≤ D) (h : PathLimit paths) :
    ∃ k, ∀ {s d B} {A : Form D d}, D ≤ s → d ≤ s → Width s A →
      budget (2*D-2) k s ≤ B → Solid (Family.solver paths) B A := by
  have a : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  obtain ⟨i,f⟩ := (LinearBVASS.fixed 2).power a
  obtain ⟨j,g⟩ := form_cost h
  rw [Nat.max_eq_right hd] at g
  obtain ⟨k,t⟩ := formula_cut_of_sat hd
  refine ⟨i+j+k,?_⟩
  intro s d B A ds l w b c m
  obtain ⟨v,r,rfl⟩ := List.mem_map.mp m
  let n := budget (2*D-2) (i+j) s
  have z : norm v.base ≤ n := by
    apply Nat.le_trans ((g _ w.size).2 v r).2.1
    unfold n budget; rw [iterate_add]
    exact mono (by omega) (Nat.le_refl _) (Nat.le_trans (f s) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _)))
  have sn : s ≤ n := LinearBVASS.grow ..
  have e : budget (2*D-2) k n ≤ B := by
    unfold budget at b; rw [iterate_add] at b; exact b
  exact (t (w.up sn) (Nat.le_trans ds sn) (Nat.le_trans l sn) z v.base_mem).up e e

def Respects (B : Nat) (P : Fin q → Vec d → Prop) (L : Unary.Input D d q) :=
  ∀ t ∈ L, ∀ x v y, P t.edge.source x → Cut B B t.label v → norm y ≤ B →
    pay x v t.edge.update y → P t.edge.target y

theorem Inside.last {G : Graph Q d} {p q : Q} (h : Inside M G p x q y) : norm y ≤ M := by
  induction h with
  | nil a => exact a
  | cons _ _ _ ih => exact ih

theorem Inside.head {G : Graph Q d} {p q : Q} (h : Inside M G p x q y) : norm x ≤ M := by
  cases h <;> assumption

theorem Respects.frozen (h : Respects B P L) (a : ∀ t ∈ L, Solid solve B t.label)
    (walk : Inside B (Unary.ordinary solve L).graph p x r y) (m : P p x) : P r y := by
  induction walk with
  | nil => exact m
  | @cons p u z q y x _ e t ih =>
    obtain ⟨i,w,l,b⟩ := (Unary.frozen_step ..).mp e
    change (Unary.tag solve L i).row.edge = _ at l
    have g : Unary.tag solve L i ∈ Unary.tags solve L := List.get_mem ..
    change pay x (Unary.tag solve L i).colour.base w z at b
    generalize Unary.tag solve L i = tag at l b g
    obtain ⟨v,d,e⟩ := List.mem_flatMap.mp g
    obtain ⟨c,j,rfl⟩ := List.mem_map.mp e
    change v.edge = _ at l
    apply ih
    have f := h v d x c.base z
    rw [l] at f
    exact f m (a _ d _ j) t.head b

theorem Respects.live (h : Respects B P L) :
    Transfers B B P (Unary.actions solve L) := by
  intro p r x y u m
  obtain ⟨i,v,t⟩ := Cut.union u
  obtain ⟨s,a⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp v).2
  obtain ⟨z,l,k⟩ := CR.act t
  rw [← beq_iff_eq.mp a]
  exact h _ (Unary.tag_mem ..) _ _ _ (by rw [beq_iff_eq.mp s]; exact m) l (CR.end_bound u) k

theorem Respects.compile (h : Respects B P L) (a : ∀ t ∈ L, Solid solve B t.label) (le : d ≤ D) :
    Transfers B B P (Unary.compile solve L le) :=
  by
    unfold Unary.compile
    apply Transfers.unrolled _ h.live
    intro p r x y e
    exact h.frozen a (CR.walk e)

end AckermannBVASS.ClockTM
