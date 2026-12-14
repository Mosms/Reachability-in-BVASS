import BoxSeparate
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

theorem backed_sample (D : Nat) :
    ∃ k, ∀ {s d q n B H} {T : Table D d q} {A : Sets D d q}
      {sel : Fin n → Fin d} {b : Vec n} {out : Output sel T b} {L : List (Fin q × Vec d)},
      let solve := Family.solver (d := d) (Scheme.paths (clockPaths D))
      TableSize s T → n ≤ s → H ≤ s → (∀ p, Width s (A p)) →
      L.length ≤ s → (∀ z ∈ L, norm z.2 ≤ s) →
      out.entries = lifts sel H (Store.sample sel T H A) solve ++ L →
      BoundedLifts sel (withLeaves T out.entries) out.marks s →
      (∀ u ∈ out.lifts solve, norm u.2 ≤ s) →
      ∀ {P}, ClosedAt B T P → Safe B P A → Listed P L → Safe B P out.failure →
      Shield D (budget (max 2 D) k s) B → Backed B P solve out := by
  obtain ⟨i,f⟩ := sample_size
  obtain ⟨j,g⟩ := sample_cost (via_limit D)
  have t : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  have e : Elementary id (fun s : Nat => s+s*2+1+s) := by elem_nat
  obtain ⟨a,u⟩ := e
  obtain ⟨b,v⟩ := t.plus max_width
  refine ⟨i+j+a+b,?_⟩
  intro s d q n B H T A sel z out L solve ht ns hs w len sm eq m l P h r y t sh
  let I := max 2 D
  let U := budget I (i+j) s
  let V := budget I (i+j+a) s
  have su : s ≤ U := LinearBVASS.grow ..
  have sv : s ≤ V := LinearBVASS.grow ..
  have uv : U+U*2+1+U ≤ V := Nat.le_trans (u U) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent a (Nat.le_refl U)))
  have big : Shield D (V+maxWidth V) B := sh.down (Nat.le_trans (v V) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent b (Nat.le_refl V))))
  have mid : Shield D U B := big.down (by omega)
  obtain ⟨len',sm'⟩ := g ht ns hs w sel
  have ju : budget (max 2 D) j s ≤ U := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
  have sz : TableSize V (withLeaves T out.entries) := by
    apply TableSize.up (saved_table (ht.up su) _ _) uv
    · rw [eq,List.length_append]
      exact Nat.le_trans (Nat.add_le_add_left len _) (Nat.le_trans len' ju)
    rw [eq]
    intro z a
    rcases List.mem_append.mp a with o|o
    · exact Nat.le_trans (sm' _ o) ju
    exact Nat.le_trans (sm _ o) su
  apply backed_of_short t _ h sz (m.up sv) (fun _ y => Nat.le_trans (l _ y) sv) big
  rw [eq]
  intro z a
  rcases List.mem_append.mp a with o|o
  · exact (h.sample r sel H).sampled solve mid (Nat.le_trans ht.dim su)
      (fun p => (f ht ns hs w sel p).up (mono (Nat.le_max_left ..) (Nat.le_add_right ..) (Nat.le_refl _)))
      (fun _ e => Nat.le_trans (sm' _ e) ju) _ o
  exact y _ o

end AckermannBVASS.ClockTM

