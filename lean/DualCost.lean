import ShallowTree
namespace AckermannBVASS.DualBasis
open Directions Scheme LinearBVASS Eliminate Invariant

theorem minimal_size : ∃ k, ∀ {n s} {P : Presburger n}, n ≤ s → Sized s P →
    ∀ x ∈ Charts.minima P, ∀ j, x j ≤ budget 2 k s := by
  obtain ⟨k,h⟩ := QE.arithmetic_bound
  refine ⟨k,?_⟩
  intro n s P l g x m j
  obtain ⟨u,v⟩ := (Charts.minima_spec P _).mp m
  obtain ⟨e,_,b⟩ := h P l g.1 g.2
  obtain ⟨L,a,c,rfl⟩ := (e x).mpr u
  have eq := v L.1 ((e _).mp ⟨L,a,Dimension.basePoint L⟩) (fun _ => Nat.le_add_right ..)
  rw [← eq]
  exact (b L a).2.1 j

theorem term_size {a : Effect d} (h : ∀ i, (a i).natAbs ≤ s) :
    SmallTerm (s+s) (term a) := by
  apply SmallTerm.addTerms
  · exact ⟨Nat.zero_le _,rename_row h (fun _ _ e => Fin.ext (congrArg (@Fin.val (d+d)) e))⟩
  apply SmallTerm.neg
  exact ⟨Nat.zero_le _,rename_row h (fun _ _ e => Fin.ext (by simpa using congrArg (@Fin.val (d+d)) e))⟩

theorem lift_size {a : AffineTerm n} (h : SmallTerm s a) : SmallTerm s (liftTerm m a) :=
  ⟨h.1,rename_row h.2 (fun _ _ e => Fin.ext (congrArg (@Fin.val (n+m)) e))⟩

theorem search_size {H : Fin m → Effect d} (h : ∀ i j, (H i j).natAbs ≤ s) :
    Sized (d*2 + m*4 + 6 + (s+s)) (search id H) := by
  unfold search
  constructor
  · rw [nodes,nodes,nodes]
    have x {α : Type} {n : Nat} (L : List α) (f : α → AffineTerm n) :
        nodes (.all (L.map fun i => nonpositive (f i))) ≤ L.length*2+1 :=
      list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl 1)
    have a := x ((List.finRange d).filter (fun j => !seen id j)) (fun j => term (unitCoeff j 1))
    have b := x (List.finRange m) (fun i => (term (H i)).scale (-1))
    have c := zeros_nodes (fun i => term (H i))
    have l := List.length_filter_le (fun j => !seen id j) (List.finRange d)
    rw [List.length_finRange] at l b
    omega
  · refine ⟨?_,?_,?_⟩
    · apply allOk; intro j _
      apply SmallTerm.up (term_size (a := unitCoeff j 1) (s := 1) ?_) (by omega)
      intro i; simp [unitCoeff]; split <;> decide
    · apply allOk; intro i _
      exact (term_size (h i)).neg.up (by omega)
    rw [BitsOk,zeros]; apply allOk; intro i _
    exact (term_size (h i)).up (by omega)

theorem system_size {H : Fin m → Effect d} (h : ∀ i j, (H i j).natAbs ≤ s) :
    Sized (d*2 + m*4 + 6 + (s+s) + (m*2+1+s+s+1)+1) (system H) := by
  apply Sized.join
  · exact (search_size h).rename (fun _ _ e => Fin.ext (congrArg (@Fin.val (d+d+m)) e))
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros; apply allOk; intro i _
  exact ((lift_size (term_size (h i))).addTerms (coord_term _).neg).up (by omega)
end AckermannBVASS.DualBasis
