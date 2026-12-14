import ReverseSize
import StoreWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Trees Scheme Rows Siblings Store Relations LinearBVASS

theorem word_count (A : List α) (k : Nat) :
    (wordsOfLength A k).length ≤ A.length^k := by
  induction k with
  | zero => simp [wordsOfLength]
  | succ k ih =>
    rw [wordsOfLength,Nat.pow_succ,Nat.mul_comm]
    exact PlaneRank.flat_bound _ _ (fun _ => by rw [List.length_map]; exact ih)

theorem choices_count (m : Nat) : (choices m).length ≤ 3*(m+1)^2 := by
  rw [← (show (List.range 3).length = 3 from List.length_range)]
  unfold choices
  apply flat_on
  intro k mem
  have := List.mem_range.mp mem
  apply Nat.le_trans (word_count ..)
  rw [List.length_finRange]
  exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_succ m) _)
    (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))

def keySize (s : Nat) := s+s*(s+1)^s
def compiledSize (s : Nat) := 2+s+keySize s+3*(keySize s+1)^2*(keySize s*(s+1))+guardSize s

theorem store_elem : Elementary id compiledSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y := guard_elem
  unfold compiledSize keySize; elem_nat

variable {E : Sets D d q} {T : Table D d q}

theorem key_size (test : Fin q → Vec n → Bool) (v : q ≤ s) (l : n ≤ s) (u : H ≤ s) :
    (index q n H test).length ≤ keySize s := by
  apply Nat.le_trans (index_size ..)
  exact Nat.add_le_add v (Nat.mul_le_mul v (Nat.le_trans
    (Nat.pow_le_pow_left (Nat.succ_le_succ u) _) (Nat.pow_le_pow_right (Nat.succ_pos _) l)))

theorem table_count (a : TableSize s T) (sel : Fin n → Fin d) (K : Fin m → Key q n)
    (E : Sets D d q) (u : m ≤ keySize s) :
    (table K E sel T).length ≤ 3*(keySize s+1)^2*(keySize s*(s+1)) := by
  have len := Nat.le_trans (choices_count m)
    (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (Nat.succ_le_succ u) 2))
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ len)
  apply PlaneRank.flat_bound
  intro L
  apply Nat.le_trans (PlaneRank.flat_bound _ _ (n := s+1) ?_)
  · rw [List.length_finRange]; exact Nat.mul_le_mul_right _ u
  intro r
  unfold rowsAt
  split
  · split <;> simp
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_succ_of_le a.rows)

theorem compiled_size (a : TableSize s T) (sel : Fin n → Fin d) (l : n ≤ s)
    (test : Fin q → Vec n → Bool) (u : H ≤ s) (e : ∀ p, Width s (E p)) :
    TableSize (compiledSize s) (compiled H test sel T E) := by
  let K := lookup q n H test
  have le (i j) : (K i).val j ≤ s := by
    have h : K i ∈ index q n H test := List.get_mem ..
    rcases (key_spec _).mp (List.mem_filter.mp h).1 with ⟨_,z⟩ | ⟨_,g⟩
    · rw [z]; exact Nat.zero_le _
    exact Nat.le_trans (g j) u
  have sz := key_size test a.states l u
  have row (z) (mem : z ∈ compiled H test sel T E) :
      z.1.children.length ≤ 2 ∧ (∀ j, (z.1.update j).natAbs ≤ s) ∧ Width (guardSize s) z.2 := by
    obtain ⟨L,h,r⟩ := List.mem_flatMap.mp mem
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp r
    have len := (choices_spec L).mp h
    exact ⟨by rw [(shape K E sel T m).1]; exact len,store_row a l e le len m⟩
  have big : s ≤ compiledSize s := by unfold compiledSize; omega
  refine ⟨Nat.le_trans a.dim big,Nat.le_trans a.ambient big,?_,?_,?_,?_,?_⟩
  · unfold compiledSize; omega
  · exact Nat.le_trans (table_count a sel K E sz) (by unfold compiledSize; omega)
  · exact fun z m => Nat.le_trans (row z m).1 (by unfold compiledSize; omega)
  · exact fun z m j => Nat.le_trans ((row z m).2.1 j) big
  exact fun z m => (row z m).2.2.up (by unfold compiledSize; omega)
end AckermannBVASS.Joint.Effective.Geometric
