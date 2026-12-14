import SiblingWidth
namespace AckermannBVASS.Inventory
open Scheme Joint.Effective.Geometric LinearBVASS Eliminate

def sepWidth (s : Nat) := s*2+1+(s*2+1+(s*2+1+1)+1)+1+(s*(s+1)+s*(s+1))

theorem sep_term (a : Effect d) (l : d ≤ s) (b : ∀ i, (a i).natAbs ≤ s+1) :
    SmallTerm (sepWidth s) (Eliminate.term a) := by
  constructor
  · simp [Eliminate.term,AffineTerm.add,AffineTerm.scale]
  intro j
  simp only [Eliminate.term,AffineTerm.add,AffineTerm.scale,Int.neg_one_mul]
  apply Nat.le_trans (Int.natAbs_add_le ..)
  rw [Int.natAbs_neg]
  apply Nat.le_trans (Nat.add_le_add (Small.rename_bound a _ b _) (Small.rename_bound a _ b _))
  unfold sepWidth
  have := Nat.mul_le_mul_right (s+1) l
  omega

theorem sep_formula (sel : Fin n → Fin d) {H : Fin m → Effect d}
    (l : d ≤ s) (t : m ≤ s) (b : ∀ i j, (H i j).natAbs ≤ s) :
    Sized (sepWidth s) (Eliminate.search sel H) := by
  have h (i) := sep_term (H i) l (fun j => Nat.le_succ_of_le (b i j))
  constructor
  · unfold Eliminate.search
    rw [nodes,nodes,nodes]
    have u : ((List.finRange d).filter fun j => !Directions.seen sel j).length ≤ s := by
      apply Nat.le_trans (List.length_filter_le ..)
      rw [List.length_finRange]; exact l
    apply Nat.le_trans (Nat.succ_le_succ (Nat.add_le_add
      (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
      (Nat.succ_le_succ (Nat.add_le_add (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
        (Nat.succ_le_succ (zeros_nodes _))))))
    rw [List.length_finRange]
    unfold sepWidth; omega
  refine ⟨?_,?_,?_⟩
  · apply allOk
    intro j _
    exact sep_term _ l (fun i => by unfold unitCoeff; split <;> simp)
  · apply allOk
    intro i _
    exact (h i).neg
  unfold Invariant.zeros
  apply allOk
  intro i _
  exact h i

theorem separator_cost : ∃ k, ∀ {s d n m} {H : Fin m → Effect d} {sel : Fin n → Fin d}
    (cl : Siblings.Closed H sel) (no : ¬ ∃ x, Directions.Valid sel H x),
    d ≤ s → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) →
    ∀ i, ((Eliminate.find sel H cl no).val i).natAbs ≤ budget 2 k s := by
  obtain ⟨i,f⟩ := arithmetic_good
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have w : Elementary id sepWidth := by unfold sepWidth; elem_nat
  obtain ⟨j,g⟩ := w
  refine ⟨j+i,?_⟩
  intro s d n m H sel cl no l t b r
  unfold Eliminate.find
  dsimp only
  let P := Eliminate.search sel H
  have h : P.minimalPoints ≠ [] := by
    obtain ⟨a,ha⟩ := exists_separator cl no
    obtain ⟨z,rfl⟩ := encode a
    obtain ⟨y,hy,_⟩ := dominated_minimal ((search_spec ..).mpr ha)
    have mem : y ∈ P.minimalPoints := (P.minimalPoints_correct y).mpr hy
    intro nil; rw [nil] at mem; contradiction
  let z := P.minimalPoints.head h
  have minimal := (P.minimalPoints_correct z).mp (List.head_mem h)
  obtain ⟨c,u,p⟩ := (Family.arithmetic P).covers z minimal.1
  have eq := minimal.2 _ c.base_mem (c.dominates_base z p)
  have a : d+d ≤ sepWidth s := by unfold sepWidth; omega
  have e := ((f P a (sep_formula sel l t b)).2 c u).2.1
  rw [eq] at e
  have zle : norm z ≤ budget 2 (j+i) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans e (mono (Nat.le_refl _) (Nat.le_refl _) (g s))
  have := Nat.le_trans (norm_covers z (r.castAdd d)) zle
  have := Nat.le_trans (norm_covers z (r.natAdd d)) zle
  change (signed z r).natAbs ≤ _
  unfold signed; omega
end AckermannBVASS.Inventory
