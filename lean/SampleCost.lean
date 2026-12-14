import StoreTable
namespace AckermannBVASS.Joint.Effective.Geometric
open Trees Scheme Rows Siblings Store Relations LinearBVASS

variable {E : Sets D d q} {T : Table D d q}

theorem answer_size (test : Fin q → Vec n → Bool) (e : ∀ p, Width s (E p))
    (v : (index q n H test).length ≤ s) {G : Sets D d (index q n H test).length}
    (b : ∀ i, Width s (G i)) (p : Fin q) :
    Width (2+(s+s)) (answer H test E G p) := by
  unfold answer
  apply Width.union [true,false] (s := s+s)
  intro i _
  cases i
  · simp only [Bool.false_eq_true, ↓reduceIte,restore]
    apply Width.up (Width.union _ _ (fun j _ => b j))
    apply Nat.add_le_add_right
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_finRange]; exact v
  exact (e p).up (Nat.le_add_left ..)

theorem sample_size : ∃ k, ∀ {s D d q n H} {T : Table D d q} {E : Sets D d q},
    TableSize s T → n ≤ s → H ≤ s → (∀ p, Width s (E p)) →
    ∀ (sel : Fin n → Fin d) p, Width (budget 2 k s) (sample sel T H E p) := by
  obtain ⟨i,f⟩ := bounded_size
  obtain ⟨j,g⟩ := store_elem
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨l,c⟩ := (LinearBVASS.fixed 2).plus (x.plus x)
  refine ⟨j+i+l,?_⟩
  intro s D d q n H T E a t u e sel p
  let test := unrestricted q n
  let B := budget 2 j s
  let R := budget 2 i B
  have sb : s ≤ B := LinearBVASS.grow ..
  have br : B ≤ R := LinearBVASS.grow ..
  have table := (compiled_size a sel t test u e).up (g s)
  have w := answer_size test (fun p => (e p).up (Nat.le_trans sb br))
    (Nat.le_trans table.states br) (f table) p
  apply w.up
  unfold budget; simp only [iterate_add]
  exact c R

theorem sample_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q n H} {T : Table D d q} {E : Sets D d q},
    TableSize s T → n ≤ s → H ≤ s → (∀ p, Width s (E p)) →
    ∀ (sel : Fin n → Fin d),
    let L := lifts sel H (sample sel T H E) (Family.solver paths)
    L.length+s ≤ budget (max 2 D) k s ∧ ∀ z ∈ L, norm z.2 ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := sample_size
  obtain ⟨j,g⟩ := lifts_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s*(s+1)^s+s) := by elem_nat
  obtain ⟨l,c⟩ := y
  refine ⟨i+j+l,?_⟩
  intro s d q n H T E a t u e sel L
  constructor
  · apply Nat.le_trans _ (Nat.le_trans (c s) (mono (Nat.le_max_left ..)
      (Nat.le_add_left ..) (Nat.le_refl _)))
    apply Nat.add_le_add_right
    apply Nat.le_trans (List.length_filterMap_le ..)
    rw [box_size]
    exact Nat.mul_le_mul a.states (Nat.le_trans (Nat.pow_le_pow_left (Nat.succ_le_succ u) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) t))
  intro z m
  have inc : s ≤ budget 2 i s := LinearBVASS.grow ..
  apply Nat.le_trans (g sel (Nat.le_trans a.ambient inc) (Nat.le_trans a.dim inc)
    (Nat.le_trans t inc) (Nat.le_trans u inc) (f a t u e sel) z m)
  apply Nat.le_trans _ (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  unfold budget; rw [iterate_add]
  exact mono (Nat.le_refl _) (Nat.le_refl _)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
