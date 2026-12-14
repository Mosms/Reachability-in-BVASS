import ReverseSize
import ActivationBound
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme Relations Rows Trees Siblings

theorem reverse_mass {solve : Unary.Solver D d} {U : Unary.Input D d q}
    {sel : Fin n → Fin d} (h : TagLimit solve U R) {y : Vec n} (l : ∀ i, y i ≤ s) :
    ((reverse solve sel U y).map fun e => edgeMagnitude e.update).sum ≤ R*(n*(R+s)) := by
  unfold reverse
  rw [List.map_map]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ h.2)
  apply PlaneRank.sum_map
  intro t m
  apply edge_upper
  intro j
  rw [Int.natAbs_neg]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (h.1 t m _) (by simpa using l j))

def massSize (s : Nat) := s*(s*(s+s))+s*(s*(s*(s+s)))

theorem reverse_budget {solve : Family.Paths D} (h : PathLimit solve) :
    ∃ k, ∀ {s d q n} {T : Table D d q} (sel : Fin n → Fin d) (M : List (Mark q n)),
      TableSize s T → n ≤ s → M.length ≤ s → (∀ z ∈ M, norm z.2 ≤ s) →
      let R := budget (max 2 D) k s
      tableBound (Family.solver solve) T R ∧ Siblings.mass (Family.solver solve) sel T M ≤ R := by
  obtain ⟨i,f⟩ := tag_size h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id massSize := by unfold massSize; elem_nat
  obtain ⟨j,b⟩ := y
  refine ⟨i+j,?_⟩
  intro s d q n T sel M a l len size
  let R := budget (max 2 D) i s
  have u : s ≤ R := LinearBVASS.grow ..
  have v : R ≤ budget (max 2 D) (i+j) s :=
    mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  obtain ⟨p,r⟩ := table_rows a
  constructor
  · exact ⟨fun t m k => Nat.le_trans ((f p).1 t m k) v,
      fun z t m k => Nat.le_trans ((f (r z)).1 t m k) v⟩
  suffices g : Siblings.mass (Family.solver solve) sel T M ≤ massSize R by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (Nat.le_trans g (b R)) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have w := Nat.mul_le_mul_left R (Nat.mul_le_mul_right (R+R) (Nat.le_trans l u))
  rw [← List.append_nil M,mass_append]
  unfold massSize
  apply Nat.add_le_add
  · simp only [Siblings.mass,Siblings.graph,List.flatMap_nil,List.append_nil]
    exact Nat.le_trans (reverse_mass (f p) (fun _ => Nat.zero_le R)) w
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans len u))
  apply PlaneRank.sum_map
  intro z m
  exact Nat.le_trans (reverse_mass (f (r z.1)) (fun j =>
    Nat.le_trans (norm_covers z.2 j) (Nat.le_trans (size z m) u))) w
end AckermannBVASS.Joint.Effective.Geometric
