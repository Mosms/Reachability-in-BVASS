import StripKeys
namespace AckermannBVASS.Joint.PlaneRank
open Planar.Paths.Corner
variable {V : OrdinaryVASS d} {I : List (Fin d)} {B : Nat}

def enlarge (V : OrdinaryVASS d) (B : Nat) :=
  B + UnaryPrune.W V + band (fare V) (B + UnaryPrune.W V)

theorem merge (conn : Strong V) (live : Effective.active V) (t : Trail V x y)
    (low : Along (Low I B) t) (m : z ∈ t.sources) (mi : i ∈ I) (ne : i ≠ j)
    (a : z.2 i ≤ B + UnaryPrune.W V) (b : z.2 j ≤ B + UnaryPrune.W V)
    (g : Linked V i j) : Along (Low (I.erase j) (enlarge V B)) t := by
  intro v hv
  obtain ⟨k,mk,h⟩ := low v hv
  by_cases eq : k = j
  · subst k
    refine ⟨i,(List.mem_erase_of_ne ne).mpr mi,?_⟩
    have c : v.2 j ≤ B + UnaryPrune.W V := Nat.le_trans h (Nat.le_add_right ..)
    rcases comparable t hv (List.mem_append_left _ m) with f | f
    · exact Nat.le_trans (linked_strip conn g live f c b).1 (Nat.add_le_add_right a _)
    exact Nat.le_trans (linked_strip conn g live f b c).2 (Nat.add_le_add_right a _)
  exact ⟨k,(List.mem_erase_of_ne eq).mpr mk,by unfold enlarge; omega⟩

theorem amount_mono (V : OrdinaryVASS d) (le : a ≤ b) : amount V a ≤ amount V b :=
  Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul (Nat.succ_le_succ le) (Nat.succ_le_succ le))))

theorem thin_aux (rank : Rank V 2) (conn : Strong V) (live : Effective.active V)
    (t : Trail V x y) (nd : t.sources.Nodup) (low : Along (Low I B) t) (len : I.length ≤ k) :
    let C := iterate (enlarge V) k B + UnaryPrune.W V
    ∃ n, n ≤ 2 * amount V C + 1 ∧ Chop V C x y n := by
  classical
  induction k generalizing I B with
  | zero =>
    have := along_start low
    obtain ⟨i,m,_⟩ := this
    have := List.length_pos_of_mem m
    omega
  | succ k ih =>
    by_cases ex : ∃ z ∈ t.sources, ∃ i ∈ I, ∃ j ∈ I, i ≠ j ∧
      z.2 i ≤ B+UnaryPrune.W V ∧ z.2 j ≤ B+UnaryPrune.W V ∧ Linked V i j
    · obtain ⟨z,m,i,mi,j,mj,ne,a,b,g⟩ := ex
      exact ih (merge conn live t low m mi ne a b g) (by rw [List.length_erase_of_mem mj]; omega)
    let f := fun z : Point V => decide (Meet I (B+UnaryPrune.W V) z)
    have mark (z) : f z = true ↔ Meet I (B+UnaryPrune.W V) z := decide_eq_true_iff
    have bound := key_count t nd f mark (fun z m i mi j mj ne a b =>
      (alternative rank live i j).resolve_right (fun h => ex ⟨z,m,i,mi,j,mj,ne,a,b,h⟩))
    obtain ⟨n,le,g⟩ := pieces t low f mark bound
    have up : B ≤ iterate (enlarge V) (k+1) B := by
      have h := iterate_ge_add (enlarge V) (fun x => by unfold enlarge UnaryPrune.W; omega) (k+1) B
      omega
    have more := Nat.add_le_add_right up (UnaryPrune.W V)
    exact ⟨n,Nat.le_trans le (Nat.succ_le_succ (Nat.mul_le_mul_left _ (amount_mono V more))),
      chop_up g more⟩

def width (V : OrdinaryVASS d) (B : Nat) := iterate (enlarge V) d B + UnaryPrune.W V

theorem thin (rank : Rank V 2) (conn : Strong V) (live : Effective.active V)
    (t : Trail V x y) (low : Along (fun z => ∃ j, z.2 j ≤ B) t) :
    ∃ n, n ≤ 2 * amount V (width V B) + 1 ∧ Chop V (width V B) x y n := by
  obtain ⟨u,_,sub,nd⟩ := Planar.Paths.Contraction.Path.simple t
  apply thin_aux rank conn live u nd (I := List.finRange d) _ (by simp)
  intro z m
  have hit : z ∈ t.sources ++ [y] := by
    rcases List.mem_append.mp m with a|a
    · exact List.mem_append_left _ (sub.subset a)
    exact List.mem_append_right _ a
  obtain ⟨j,h⟩ := low _ hit
  exact ⟨j,List.mem_finRange _,h⟩
end AckermannBVASS.Joint.PlaneRank
