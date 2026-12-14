import Coefficients
namespace AckermannBVASS.Scheme
open Invariant

def SafeTerms (K : Nat) (A : Terms d n) := ∀ j, SmallTerm K (A j)

theorem guard_cost (w : Word d) (A : Terms d n) (h : SafeTerms K A)
    (lim : K + wordMagnitude w ≤ B) : BitsOk B (guard A w) := by
  have step : BitsOk B (nonnegative A) :=
    allOk _ _ (fun j _ => ((h j).neg.up (by omega : K ≤ B)))
  induction w generalizing K A with
  | nil => exact step
  | cons a w ih =>
    have up : SafeTerms (K+edgeMagnitude a) (shift A a) :=
      fun j => (h j).addTerms ⟨edge_abs_le a j,fun _ => Nat.zero_le _⟩
    have le : K+edgeMagnitude a+wordMagnitude w ≤ B := by
      simpa [wordMagnitude,Nat.add_assoc] using lim
    exact ⟨step,ih _ up le (allOk _ _ (fun j _ => (up j).neg.up (by omega)))⟩

def expense (bs : List (Block d)) := (bs.map fun b => 2 * wordMagnitude b.word).sum

theorem encode_cost (bs : List (Block d)) (A C : Terms d n) (h : SafeTerms K A)
    (g : SafeTerms K C) (pos : 1 ≤ B) (lim : 2*(K+expense bs) ≤ B) :
    BitsOk B (encode bs A C) := by
  induction bs generalizing K n with
  | nil =>
    rw [encode]
    exact allOk _ _ (fun j _ => ((h j).addTerms (g j).neg).up (by omega))
  | cons b bs ih =>
    have cnt : BitsOk B (count n b.loop) := by
      unfold count
      split
      · exact ⟨Nat.zero_le _,fun _ => Nat.zero_le _⟩
      exact allOk _ _ (fun j _ => (coord_term _).up pos)
    let M := wordMagnitude b.word
    have t : 2*(K+(2*M+expense bs)) ≤ B := lim
    have l : SafeTerms K (lift A) := fun j => (h j).pushOne
    have last : SafeTerms (K+M) (lastStart A b.word) := fun j =>
      (l j).addTerms (scaled _ _ (wordEffect_abs_le ..))
    have next : SafeTerms (K+M+M) (shift (lastStart A b.word) (wordEffect b.word)) :=
      fun j => (last j).addTerms ⟨wordEffect_abs_le ..,fun _ => Nat.zero_le _⟩
    have endpt : SafeTerms (K+M+M) (lift C) := fun j => (g j).pushOne.up (by omega)
    rw [encode,Presburger.bind,Presburger.bind]
    exact ⟨cnt,guard_cost _ _ l (by unfold M at *; omega),
      guard_cost _ _ last (by unfold M at *; omega),ih _ _ next endpt (by omega)⟩

theorem word_cost {V : OrdinaryVASS d} (m : w ∈ boundedWords (V.edges.map Edge.update) K) :
    wordMagnitude w ≤ K * UnaryPrune.W V := by
  obtain ⟨le,all⟩ := (boundedWords_correct ..).mp m
  have h : wordMagnitude w ≤ (w.map edgeMagnitude).length * UnaryPrune.W V := by
    apply LinearBVASS.sumCost
    intro u hu
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (all e he)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    exact Siblings.summand (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [List.length_map] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right _ le)

theorem limit_coeff (t : PathTest n) (K : Nat) :
    BitsOk (2*(1+K*(2*(K*UnaryPrune.W t.vass)))) (eliminate t K) := by
  unfold eliminate
  rw [BitsOk]
  apply allOk
  intro bs m
  obtain ⟨len,all⟩ := (boundedWords_correct ..).mp (List.mem_filter.mp m).1
  have lim : expense bs ≤ K*(2*(K*UnaryPrune.W t.vass)) := by
    unfold expense
    apply Nat.le_trans (LinearBVASS.sumCost _ (b := 2*(K*UnaryPrune.W t.vass)) ?_)
      (Nat.mul_le_mul_right _ (by simpa using len : (bs.map fun b => 2 * wordMagnitude b.word).length ≤ K))
    intro z h
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
    obtain ⟨w,hw,h⟩ := List.mem_flatMap.mp (all b hb)
    simp at h
    rcases h with rfl|rfl <;> exact Nat.mul_le_mul_left _ (word_cost hw)
  rw [BitsOk]
  exact encode_cost _ _ _ (K := 1) (fun _ => coord_term _) (fun _ => coord_term _) (by omega) (by omega)
end AckermannBVASS.Scheme
