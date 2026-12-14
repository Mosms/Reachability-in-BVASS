import GeometricSolver
namespace AckermannBVASS.Joint.PlaneRank
open LinearBVASS

theorem sum_map (L : List α) (f : α → Nat) (h : ∀ a ∈ L, f a ≤ n) :
    (L.map f).sum ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun b m => h b (by simp [m]))) (h a (by simp))

theorem flat_bound (L : List α) (f : α → List β) (h : ∀ a, (f a).length ≤ n) :
    (L.flatMap f).length ≤ L.length*n := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h a)

def size (V : OrdinaryVASS d) := V.states + V.edges.length + UnaryPrune.W V

structure Room (V : OrdinaryVASS d) (n : Nat) : Prop where
  states : V.states ≤ n
  count : V.edges.length ≤ n*((n+1)*(n+1))^(n-V.states)
  mag : ∀ e ∈ V.edges, edgeMagnitude e.update ≤ n

variable {V : OrdinaryVASS d}

theorem room : Room V (size V) := by
  constructor
  · unfold size; omega
  · refine Nat.le_trans (show V.edges.length ≤ size V * 1 from ?_) ?_
    · rw [Nat.mul_one]; unfold size; omega
    exact Nat.mul_le_mul_left _ (Nat.pow_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  · intro e m
    have h : edgeMagnitude e.update ≤ (V.edges.map fun a => edgeMagnitude a.update).sum :=
      Siblings.summand (List.mem_map.mpr ⟨_,m,rfl⟩)
    unfold size UnaryPrune.W; omega

theorem Room.sub (h : Room V n) (L : List (Fin V.states)) (le : L.length < V.states) :
    Room (induced V L) n := by
  have s := h.states
  refine ⟨Nat.le_trans (Nat.le_of_lt le) s,?_,?_⟩
  · have bound : (induced V L).edges.length ≤ L.length*(L.length*V.edges.length) := by
      apply Nat.le_trans (flat_bound _ _ (n := L.length*V.edges.length) ?_)
      · simp
      intro a
      apply Nat.le_trans (flat_bound _ _ (n := V.edges.length) ?_)
      · simp
      intro b
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_map ..))
    apply Nat.le_trans bound
    rw [← Nat.mul_assoc,Nat.mul_comm]
    let b := (n+1)*(n+1)
    calc
      _ ≤ n*b^(n-V.states)*b := Nat.mul_le_mul h.count (Nat.mul_le_mul (by omega) (by omega))
      _ = n*b^(n-V.states+1) := by rw [Nat.pow_succ,Nat.mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
        (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (show n-V.states+1 ≤ n-L.length by omega))
  · intro e m
    simp only [induced,List.mem_flatMap,List.mem_map,List.mem_filter] at m
    obtain ⟨_,_,_,_,_,⟨⟨a,m,rfl⟩,_⟩,rfl⟩ := m
    exact h.mag a m

theorem projected_size (V : OrdinaryVASS (d+1)) (i : Fin (d+1)) (B : Nat) :
    size (V.projectBounded i B) ≤ V.states*(B+1) + V.edges.length*((B+1)*(B+1)) +
      (1+V.edges.length*((B+1)*(B+1))*(d*UnaryPrune.W V)) := by
  let A := V.projectBounded i B
  have E : A.edges.length ≤ V.edges.length*((B+1)*(B+1)) := by
    apply flat_bound
    intro a
    apply Nat.le_trans (flat_bound _ _ (n := B+1) ?_)
    · simp
    intro b
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (List.length_finRange ..))
  refine Nat.add_le_add (Nat.add_le_add (Nat.le_refl _) E) (Nat.add_le_add_left ?_ 1)
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ E)
  apply sum_map
  intro e m
  simp only [OrdinaryVASS.projectBounded,List.mem_flatMap,List.mem_map] at m
  obtain ⟨a,g,_,_,_,_,rfl⟩ := m
  have ma : edgeMagnitude a.update ≤ (V.edges.map fun a => edgeMagnitude a.update).sum :=
    Siblings.summand (List.mem_map.mpr ⟨_,g,rfl⟩)
  unfold edgeMagnitude
  generalize eq : List.ofFn _ = L
  have len := List.length_ofFn (f := fun j => ((dropCoordinate i a.update) j).natAbs)
  rw [eq] at len
  rw [← show L.map id = L by simp]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_of_eq len))
  apply sum_map
  intro z hz
  rw [← eq] at hz
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  exact Nat.le_trans (edge_abs_le a.update (skipCoordinate i j)) (Nat.le_trans ma (Nat.le_add_left ..))
end AckermannBVASS.Joint.PlaneRank
