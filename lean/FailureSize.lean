import SplitCost
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS Scheme PlaneRank Invariant

def storeCut (s : Nat) := (2+s+(s+1+(s+1)^s*(s*s))+s)^(12*2^s)
def storeCount (s : Nat) := s*((storeCut s+1)*((storeCut s+1)*1))
def storeSize (s : Nat) :=
  let u := storeCut s+1
  s*u+s*(u*u)+(1+s*(u*u)*(s*s))+(storeCut s+3)

theorem store_limit {V : OrdinaryVASS d} (i : Fin d → Fin n) {L : LinearChart n}
    (ds : d ≤ s) (v : PlaneRank.size V ≤ s) (base : norm L.1 ≤ s) :
    UnaryPrune.bound V (target V i L) ≤ storeCut s := by
  unfold PlaneRank.size at v
  have st : V.states ≤ s := by omega
  have f : fare V ≤ (s+1)^s*(s*s) := by
    have h := Flat.number_words (V.edges.map Edge.update) V.states
    rw [List.length_map] at h
    have z : (V.edges.length+1)^V.states ≤ (s+1)^s :=
      Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (Nat.succ_pos _) st)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans h z))
    apply sum_map
    intro w m
    obtain ⟨l,g⟩ := (boundedWords_correct ..).mp m
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (Nat.le_trans l st))
    apply sum_map
    intro a h
    obtain ⟨e,r,rfl⟩ := List.mem_map.mp (g a h)
    exact Nat.le_trans (room.mag e r) v
  have t : norm (target V i L) ≤ s+1+(s+1)^s*(s*s) :=
    norm_upper _ (fun j => Nat.add_le_add (Nat.succ_le_succ
      (Nat.le_trans (norm_covers _ (i j)) base)) f)
  unfold UnaryPrune.bound cutoff storeCut
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ds)))

theorem pin_size (i : Fin n) (u : Fin (B+1)) : Sized (B+1) (pin i u.val) := by
  simp [Sized,pin,nodes,BitsOk,SmallTerm,coordinateRow]
  intro j; split <;> simp

variable {a : Atom n}
theorem stored_size (V : OrdinaryVASS (d+1)) (p q : Fin V.states) (i j : Fin (d+1) → Fin n)
    (b : Vec (d+1)) (dim : a.test.dimension = d+1) (ok : Rank V a.rank)
    (hd : d+1 ≤ D) (ds : d+1 ≤ s) (v : PlaneRank.size V ≤ s)
    (limit : UnaryPrune.bound V b ≤ storeCut s) :
    SplitSize D (storeCount s) (storeSize s) (expressStored V p q i j b a dim ok).val := by
  unfold expressStored
  have le := Nat.succ_le_succ limit
  refine SplitSize.up (s := storeSize s) ?_ (Nat.mul_le_mul ds (Nat.mul_le_mul le
    (Nat.mul_le_mul_right 1 le))) (Nat.le_refl _)
  apply split_index; intro k
  apply split_index; intro u
  apply split_index; intro w
  rw [congr_val]
  apply split_one
  · have z := pin_size (i k) u
    have y := pin_size (j k) w
    have m : Sized (UnaryPrune.bound V b+3) ((pin (i k) u.val).and (pin (j k) w.val)) :=
      ⟨show 3 ≤ _ by omega,z.2.up (by omega),y.2.up (by omega)⟩
    exact m.up (by unfold storeSize; dsimp only; omega)
  · exact Nat.le_trans (Nat.le_succ _) hd
  unfold PlaneRank.size at v
  have l : V.edges.length ≤ s := by omega
  have e := Nat.mul_le_mul l (Nat.mul_le_mul le le)
  exact Nat.le_trans (projected_size V k _) (Nat.le_trans (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (show V.states ≤ s by omega) le) e)
    (Nat.add_le_add_left (Nat.mul_le_mul e (Nat.mul_le_mul (show d ≤ s by omega)
      (show UnaryPrune.W V ≤ s by omega))) 1)) (Nat.le_add_right ..))

theorem failure_size {L : LinearChart n} (V : OrdinaryVASS d) (p q : Fin V.states)
    (i j : Fin d → Fin n) (dim : a.test.dimension = d) (ok : Rank V a.rank)
    (eq : ∀ x, a.test.holds x ↔ Path V.graph p (project i x) q (project j x))
    (no : ¬ ∃ x, L.holds x ∧ CoverAt V.graph (target V i L) p (project i x))
    (hd : d ≤ D) (ds : d ≤ s) (v : PlaneRank.size V ≤ s) (base : norm L.1 ≤ s) :
    SplitSize D (storeCount s) (storeSize s)
      (reduceFailure (L := L) V p q i j a dim ok eq (target V i L) no).val := by
  cases d with
  | zero => exact False.elim (no ⟨_,Dimension.basePoint L,p,_,.nil,fun i => Fin.elim0 i⟩)
  | succ d => exact stored_size V p q i j _ dim ok hd ds v (store_limit i ds v base)
end AckermannBVASS.Joint.Effective.Geometric
