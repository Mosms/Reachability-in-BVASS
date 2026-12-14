import SparseFormula
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r : Fin q} {x y : Vec d} {a b : Effect d}
open Spine Relations Invariant Scheme
variable {U : Unary.Input D d q}

def guardCost (s : Nat) := 1 + mergeSize (s+s+s) (s*2+1+(s+s)) + 1
def guessCount (s : Nat) := s*(s+s+1)^s
def guessCost (s : Nat) := s+guessCount s+(1+guessCount s*(s*(s+(s+s))))

structure SparseSize (s t : Nat) (U : Unary.Input D d q) (W K : Nat) : Prop where
  ambient : D ≤ s
  dim : d ≤ s
  states : q ≤ s
  w : W ≤ s
  k : K ≤ s
  len : U.length ≤ s
  update : ∀ a ∈ U, ∀ i, (a.edge.update i).natAbs ≤ s
  label : ∀ a ∈ U, Width t a.label

variable {W K : Nat}

theorem guesses_length (h : SparseSize s t U W K) :
    (guesses U W K).length ≤ guessCount s := by
  apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := (K+W+1)^d) ?_)
  · exact Nat.mul_le_mul h.len (Nat.le_trans (Nat.pow_le_pow_left
      (Nat.succ_le_succ (Nat.add_le_add h.k h.w)) _) (Nat.pow_le_pow_right (Nat.succ_pos _) h.dim))
  intro a
  rw [List.length_map,← Small.box_length]
  exact List.length_filter_le ..

theorem guesses_mem {g : Guess D d q} (h : g ∈ guesses U W K) :
    g.1 ∈ U ∧ ∀ i, g.2 i ≤ K+W := by
  obtain ⟨a,m,f⟩ := List.mem_flatMap.mp h
  obtain ⟨v,e,rfl⟩ := List.mem_map.mp f
  exact ⟨m,(boxVectors_correct ..).mp (List.mem_filter.mp e).1⟩

theorem subsets_len (L : List α) : (subsets L).length = 2^L.length := by
  induction L with
  | nil => rfl
  | cons a L ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem guessed_size (h : SparseSize s t U W K) {L} (l : L.Sublist (guesses U W K)) :
    PlaneRank.size (guessed L) ≤ guessCost s := by
  have len := Nat.le_trans l.length_le (guesses_length h)
  have cnt : (guessed L).edges.length ≤ guessCount s := by simpa [guessed] using len
  apply Nat.add_le_add (Nat.add_le_add h.states cnt)
  apply Nat.add_le_add_left
  apply Nat.le_trans (PlaneRank.sum_map _ _ (n := s*(s+(s+s))) ?_) (Nat.mul_le_mul_right _ cnt)
  intro e m
  obtain ⟨g,p,rfl⟩ := List.mem_map.mp m
  obtain ⟨n,b⟩ := guesses_mem (l.subset p)
  apply Nat.le_trans (edge_upper _ (M := s+(s+s)) ?_) (Nat.mul_le_mul_right _ h.dim)
  intro i
  have := h.update _ n i
  have := Nat.le_trans (b i) (Nat.add_le_add h.k h.w)
  simp only [addEffect,intVec]
  omega

theorem guarded_width (h : SparseSize s t U W K) {L} (l : L.Sublist (guesses U W K))
    {F : Form D (d+d)} (f : Width u F) :
    Width (u+L.length*(t+guardCost s)) (guardList F L) := by
  induction L with
  | nil => simpa [guardList]
  | cons g L ih =>
    obtain ⟨a,b⟩ := guesses_mem (l.subset List.mem_cons_self)
    rw [guardList,List.length_cons,Nat.succ_mul]
    unfold insist
    apply Width.up ((ih ((List.Sublist.cons g (List.Sublist.refl _)).trans l)).join
      (h.label _ a) (b := s*2+1+(s+s)) ?_ _)
    · have l := h.dim
      have m : mergeSize (d+d+d) (s*2+1+(s+s)) ≤ mergeSize (s+s+s) (s*2+1+(s+s)) := by
        unfold mergeSize; width_mono
      unfold guardCost; omega
    have := h.dim
    refine ⟨Nat.le_trans (zeros_nodes _) (by omega),?_⟩
    unfold zeros; apply allOk; intro i _
    have term : SmallTerm (s+s) (.const (d+d+d) (-(g.2 i : Int))) :=
      ⟨by simpa [AffineTerm.const] using Nat.le_trans (b i) (Nat.add_le_add h.k h.w),
        fun _ => Nat.zero_le _⟩
    exact ((coord_term _).addTerms term).up (by omega)

end AckermannBVASS.Joint.Effective.Geometric
