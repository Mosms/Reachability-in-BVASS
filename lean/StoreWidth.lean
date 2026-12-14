import FibreCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Trees Scheme Rows Siblings Store Invariant Relations LinearBVASS

def offsetSize (s : Nat) := s+s*2+1+s
def attachSize (s : Nat) := s+2*(offsetSize s+actionCost s s 0+postCost s)
def guardSize (s : Nat) := attachSize s+(s+0+1)+1+mergeSize (s+0) (s*2+1+s+2*s+s)+1

theorem guard_elem : Elementary id guardSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold guardSize attachSize offsetSize actionCost postCost mergeSize
  elem_nat

variable {K : Fin m → Key q n} {E : Sets D d q} {sel : Fin n → Fin d}
    {T : Table D d q}

theorem attach_size (u : D ≤ s) (v : d ≤ s) (e : ∀ p, Width s (E p))
    (K : Fin m → Key q n) (L : List (Fin m)) {F : Form D d} (h : Width s F) :
    Width (s+L.length*(offsetSize s+actionCost s s 0+postCost s)) (attach K E L F) := by
  induction L with
  | nil => simpa [attach] using h
  | cons i L ih =>
    have a : Width (offsetSize s) (offset K E i) := by
      unfold offset offsetSize
      split
      · exact (e _).up (by omega)
      exact (point_size _ (norm_upper _ (fun _ => Nat.le_refl 0))).up (by omega)
    have b : actionCost D d 0 ≤ actionCost s s 0 := by unfold actionCost mergeSize; width_mono
    have c : postCost d ≤ postCost s := by unfold postCost mergeSize; width_mono
    rw [attach,List.length_cons,Nat.succ_mul]
    apply (ih.post (a.action (a := fun _ => 0) (s := 0) (fun _ => Nat.le_refl 0))).up
    omega

theorem guard_size (u : D ≤ s) (v : d ≤ s) (l : n ≤ s) {F : Form D d}
    (h : Width (attachSize s) F) (sel : Fin n → Fin d) {a : Effect d} {t y : Vec n}
    (x : ∀ j, (a j).natAbs ≤ s) (r : ∀ j, t j ≤ s) (w : ∀ j, y j ≤ 2*s) :
    Width (guardSize s) (Store.guard sel t a y F) := by
  unfold Store.guard
  apply Width.up (h.join (trivial_size D 0) (b := s*2+1+s+2*s+s) ?_ _)
  · unfold guardSize mergeSize; width_mono
  refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
  unfold zeros; apply allOk; intro j _
  have z : SmallTerm (s+2*s+s) (.const (d+0) (a (sel j) + y j - t j)) := by
    refine ⟨?_,fun _ => Nat.zero_le _⟩
    simp only [AffineTerm.const]
    have := x (sel j)
    have := r j
    have := w j
    omega
  exact ((coord_term _).addTerms z).up (by omega)

theorem store_row (a : TableSize s T) (l : n ≤ s) (e : ∀ p, Width s (E p))
    (k : ∀ i j, (K i).val j ≤ s) {L : List (Fin m)} (len : L.length ≤ 2)
    {r : Fin m} {z} (mem : z ∈ rowsAt K E sel T L r) :
    (∀ j, (z.1.update j).natAbs ≤ s) ∧ Width (guardSize s) z.2 := by
  unfold rowsAt at mem
  split at mem
  · split at mem
    · obtain rfl := List.mem_singleton.mp mem
      refine ⟨fun _ => Nat.zero_le _,?_⟩
      apply (point_size _ (norm_upper _ (fun _ => Nat.le_refl 0))).up
      have := a.dim
      have := a.ambient
      unfold guardSize attachSize offsetSize
      omega
    contradiction
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp mem
  have p := (List.mem_filter.mp ht).1
  refine ⟨a.updates t p,guard_size a.ambient a.dim l ?_ sel (a.updates t p) (k r) ?_⟩
  · exact (attach_size a.ambient a.dim e K L (a.labels t p)).up
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)
  intro j
  unfold value sumList
  rw [List.map_map]
  exact Nat.le_trans (PlaneRank.sum_map _ _ (fun i _ => k i j)) (Nat.mul_le_mul_right _ len)
end AckermannBVASS.Joint.Effective.Geometric
