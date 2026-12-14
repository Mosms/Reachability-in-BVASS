import OneWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Relations Trees Spine Scheme LinearBVASS

variable {T : Table D d q}

theorem empty_width (p : Fin q) (s : Nat) : Width s (Strata.empty D d q p) :=
  (Width.union ([] : List (Form D d)) id (s := s) (by simp)).up (by simp)

def firstWidth (s : Nat) := s+(leafWidth s+s+postCost s)

theorem first_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → ∀ (le : d ≤ D) p,
      Width (budget (max 2 D) k s) (Strata.levels T (Family.solver paths) le 0 p) := by
  obtain ⟨i,g⟩ := unary_width h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id firstWidth := by unfold firstWidth leafWidth actionCost postCost mergeSize; elem_nat
  obtain ⟨j,f⟩ := y
  refine ⟨i+j,?_⟩
  intro s d q T a le p
  let B := budget (max 2 D) i s
  have u : s ≤ B := LinearBVASS.grow ..
  have l := Nat.le_trans a.dim u
  apply (apply_width (g (table_rows a).1 le a.ambient a.states)
    (seed_width (a.up u) (fun i => empty_width i B)) p).up
  unfold budget; rw [iterate_add]
  apply Nat.le_trans _ (Nat.le_trans (f B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  have := Nat.le_trans a.states u
  unfold firstWidth postCost mergeSize
  width_mono

def extensionSize (s : Nat) := 1+s+(s*(s*(s+s))+s*(s*(s*(s+s))))+
  (s+(s+actionCost s s 0)+postCost s)

theorem extension_elem : Elementary id extensionSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold extensionSize actionCost postCost mergeSize; elem_nat

theorem extension_size (a : TableSize s T) {F : Sets D d q} (g : ∀ p, Width s (F p)) :
    UnaryRows (extensionSize s) (extendRows T id F) := by
  obtain ⟨l,r⟩ := table_rows a
  have big : s ≤ extensionSize s := by unfold extensionSize; omega
  have pos : 0 < extensionSize s := by unfold extensionSize; omega
  constructor
  · apply Nat.le_trans _ (Nat.le_mul_of_pos_right _ (Nat.mul_pos pos (Nat.add_pos_left pos _)))
    rw [extendRows,List.length_append]
    have len : (List.finRange q).length ≤ s := by rw [List.length_finRange]; exact a.states
    apply Nat.le_trans (Nat.add_le_add l.len (Nat.le_trans (PlaneRank.flat_bound _ _
      (n := s*(s*(s+s))) (fun i => by rw [List.length_map]; exact (r i).len))
      (Nat.mul_le_mul_right _ len)))
    unfold extensionSize; omega
  · intro t mem j
    rcases List.mem_append.mp mem with m | m
    · exact Nat.le_trans (l.update t m j) big
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
    exact Nat.le_trans ((r i).update u h j) big
  intro t mem
  rcases List.mem_append.mp mem with m | m
  · exact (l.label t m).up big
  obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨u,h,rfl⟩ := List.mem_map.mp m
  apply (((r i).label u h).post ((g i).action (a := fun _ => 0) (s := 0)
    (fun _ => Nat.le_refl 0))).up
  have := a.ambient
  have := a.dim
  apply Nat.le_trans _ (Nat.le_add_left ..)
  unfold postCost actionCost mergeSize; width_mono

theorem levels_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → ∀ (le : d ≤ D) {n}, n ≤ 1 →
      ∀ p, Width (budget (max 2 D) k s) (Strata.levels T (Family.solver paths) le n p) := by
  obtain ⟨i,g⟩ := first_width h
  obtain ⟨j,f⟩ := extension_elem
  obtain ⟨k,w⟩ := unary_width h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s+(s+s+postCost s)) := by unfold postCost mergeSize; elem_nat
  obtain ⟨l,u⟩ := y
  refine ⟨i+j+k+l,?_⟩
  intro s d q T a le n ns p
  rcases Nat.eq_zero_or_pos n with e | e
  · subst n; exact (g a le p).up (mono (Nat.le_refl _) (by omega) (Nat.le_refl _))
  obtain rfl : n = 1 := by omega
  let B := budget (max 2 D) i s
  let C := budget (max 2 D) j B
  let U := budget (max 2 D) k C
  have sb : s ≤ B := LinearBVASS.grow ..
  have bc : B ≤ C := LinearBVASS.grow ..
  have cu : C ≤ U := LinearBVASS.grow ..
  have su := Nat.le_trans sb (Nat.le_trans bc cu)
  have inc : extensionSize B ≤ C := Nat.le_trans (f B)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have sz := extension_size (a.up sb) (g a le)
  have du := Nat.le_trans a.dim su
  have qu := Nat.le_trans a.states su
  have se : s ≤ extensionSize B := by unfold extensionSize; omega
  have mat := w sz le (Nat.le_trans a.ambient se) (Nat.le_trans a.states se)
  apply (apply_width mat (g a le) p).up
  unfold budget; rw [iterate_add,iterate_add,iterate_add]
  apply Nat.le_trans _ (Nat.le_trans (u U) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  have bu := Nat.le_trans bc cu
  have wu : budget (max 2 D) k (extensionSize B) ≤ U :=
    mono (Nat.le_refl _) (Nat.le_refl _) inc
  unfold postCost mergeSize
  width_mono
end AckermannBVASS.Joint.Effective.Geometric
