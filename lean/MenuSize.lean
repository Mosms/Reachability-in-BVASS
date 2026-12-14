import ClockedProgram
namespace AckermannBVASS.Joint.Effective.Geometric
open LinearBVASS PlaneRank Scheme

theorem row_count : ∃ k, ∀ {s d} {V : OrdinaryVASS d}, d ≤ s → PlaneRank.size V ≤ s →
    (DualBasis.rows V.generators).length ≤ budget 2 k s := by
  obtain ⟨i,g⟩ := QE.arithmetic_bound
  have x : Elementary id (fun t : Nat => t) := initial fun _ => Nat.le_refl _
  have a : Elementary id dualInput := by unfold dualInput; elem_nat
  obtain ⟨k,b⟩ := a
  refine ⟨k+i,?_⟩
  intro s d V l u
  unfold PlaneRank.size at u
  have st : V.states ≤ s := by omega
  have ew : V.states * UnaryPrune.W V ≤ s*s := Nat.mul_le_mul st (by omega)
  have c : V.shortCycles.length ≤ s*((s+1)^s) := Nat.le_trans (cycle_count V)
    (Nat.mul_le_mul st (Nat.le_trans (Nat.pow_le_pow_left (show V.edges.length+1 ≤ s+1 by omega) _)
      (Nat.pow_le_pow_right (Nat.succ_pos _) st)))
  have lim : dualInput s ≤ budget 2 k s := b s
  unfold dualInput at lim
  have t := (DualBasis.system_size (generator_abs V)).up (show _ ≤ budget 2 k s by omega)
  have r := (g (DualBasis.system V.generators) (by omega) t.1 t.2).2.1
  unfold DualBasis.rows budget
  rw [List.length_map,List.length_attach,iterate_add]
  exact Nat.le_trans (Charts.minima_length _) r

theorem tags_len (C k : Nat) : (allTags C k).length ≤ (C+1)^k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    rw [allTags,Nat.pow_succ,Nat.mul_comm]
    refine Nat.le_trans (flat_bound _ _ (n := (C+1)^k) ?_) (by simp)
    intro t; exact Nat.le_trans (Nat.le_of_eq (List.length_map _)) ih

theorem controls_len (C k n : Nat) : (taggedControls C k n).length ≤ n*(C+1)^k := by
  refine Nat.le_trans (flat_bound _ _ (n := (C+1)^k) ?_) (by simp)
  intro p; rw [List.length_map]; exact tags_len C k

theorem potential_abs {V : OrdinaryVASS d} {h : Effect d} (p q : Fin V.states)
    (ds : d ≤ s) (v : PlaneRank.size V ≤ s) (row : ∀ j, (h j).natAbs ≤ b) :
    (V.potential h p q).natAbs ≤ s*(b*(s*s)) := by
  unfold OrdinaryVASS.potential
  cases e : ((V.shortWalks p q).map (fun w => grade h (wordEffect w))).min? with
  | none => exact Nat.zero_le _
  | some m =>
    obtain ⟨w,g,rfl⟩ := List.mem_map.mp (List.min?_mem e)
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply grade_abs row
    intro t
    have l := ((boundedWords_correct ..).mp (List.mem_filter.mp g).1).1
    unfold PlaneRank.size at v
    exact Nat.le_trans (wordEffect_abs_le ..) (Nat.le_trans (PlaneRank.mass_le (V.shortWalks_sound _ _ g))
      (Nat.mul_le_mul (Nat.le_trans l (by omega)) (by omega)))

theorem mid_bound {A : List (Atom n)} {L : LinearChart n} (per : FitsInput A L.2 s)
    (base : norm L.1 ≤ s) (small : N ≤ s) (j : Fin n) :
    mid L N j ≤ s+(s+1)*(s*s) := by
  rw [midpoint]
  apply Nat.add_le_add (Nat.le_trans (norm_covers _ _) base)
  apply Nat.mul_le_mul (Nat.succ_le_succ small)
  unfold periodSum monoidSum
  apply total_fin per.length
  intro i; simp only [Nat.one_mul]
  exact Nat.le_trans (norm_covers _ _) (per.periods _ (List.get_mem _ i))

def theta (s b : Nat) := s*(b*(s+(s+1)*(s*s))) + s*(b*(s*s)) + s*(b*(s*s)) + 1

theorem threshold_abs {V : OrdinaryVASS d} {h : Effect d} (p q : Fin V.states)
    (i j : Fin d → Fin n) {A : List (Atom n)} {L : LinearChart n} (per : FitsInput A L.2 s)
    (base : norm L.1 ≤ s) (small : N ≤ s) (ds : d ≤ s) (v : PlaneRank.size V ≤ s)
    (row : ∀ t, (h t).natAbs ≤ b) :
    (grade h (delta i j (mid L N)) + V.potential h p p - V.potential h p q + 1).toNat ≤ theta s b := by
  have a : (grade h (delta i j (mid L N))).natAbs ≤ s*(b*(s+(s+1)*(s*s))) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ ds)
    apply grade_abs row
    intro t
    have u := mid_bound per base small (i t)
    have w := mid_bound per base small (j t)
    unfold delta; omega
  have x := potential_abs p p ds v row
  have y := potential_abs p q ds v row
  unfold theta; omega
def tagBound (s m b : Nat) := s*(m*theta s b+1)^m

theorem ceiling_size : ∃ k, ∀ {n s d N} {V : OrdinaryVASS d} (p q : Fin V.states)
    (i j : Fin d → Fin n) {A : List (Atom n)} {L : LinearChart n}, FitsInput A L.2 s →
    norm L.1 ≤ s → N ≤ s → d ≤ s → PlaneRank.size V ≤ s →
    ceiling V p q i j L N ≤ budget 2 k s := by
  obtain ⟨u,g⟩ := row_count
  obtain ⟨v,h⟩ := row_bound
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id (fun s => budget 2 u s) := ⟨_,fun _ => Nat.le_refl _⟩
  have b : Elementary id (fun s => budget 2 v s) := ⟨_,fun _ => Nat.le_refl _⟩
  have t : Elementary id (fun s => tagBound s (budget 2 u s) (budget 2 v s)) := by
    unfold tagBound theta; elem_nat
  obtain ⟨k,f⟩ := t
  refine ⟨k,?_⟩
  intro n s d N V p q i j A L per base small ds size
  have l := g ds size
  have z := h ds size
  have st : V.states ≤ s := by unfold PlaneRank.size at size; omega
  apply Nat.le_trans _ (f s)
  unfold ceiling tagBound
  apply Nat.le_trans (controls_len ..)
  apply Nat.mul_le_mul st
  apply Nat.le_trans _ (Nat.pow_le_pow_right (Nat.succ_pos _) l)
  apply Nat.pow_le_pow_left
  apply Nat.succ_le_succ
  apply total_fin l
  intro e
  exact threshold_abs p q i j per base small ds size (z _ (List.get_mem _ e))

theorem menu_size {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
    {L : LinearChart n} {ret : List (Effect d)} (ok : Rank V r) (good : Open V p q i j L ret)
    (N : Nat) (anchor : (atom V ok p q i j).test.holds (L.advance N).1)
    (v : PlaneRank.size V ≤ s) (le : ceiling V p q i j L N ≤ K) :
    ((package ok good).make N anchor).val.length ≤ (s+1)^K*((s+1)^K) := by
  unfold package
  dsimp only
  unfold PlaneRank.size at v
  apply Nat.le_trans (flat_bound _ _ (n := (s+1)^K) ?_)
  · apply Nat.mul_le_mul_right
    rw [List.length_attach]
    apply Nat.le_trans (List.length_filter_le ..)
    apply Nat.le_trans (List.length_filter_le ..)
    apply Nat.le_trans (Flat.number_words ..)
    rw [List.length_map]
    exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (Nat.succ_pos _) le)
  intro w
  rw [List.length_map]
  apply Nat.le_trans (Flat.number_words ..)
  rw [List.length_finRange]
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (Nat.succ_pos _) le)
end AckermannBVASS.Joint.Effective.Geometric
