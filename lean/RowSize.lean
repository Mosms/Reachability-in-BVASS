import DistinctRows
namespace AckermannBVASS.Small

def weight (a : AffineTerm n) := a.constant.natAbs +
  (List.ofFn fun j => (a.coefficients j).natAbs).sum

def radius : EquationSystem n → Nat
  | [] => 1
  | a::E => (2*(weight a * radius E)+1)*radius E

theorem radius_pos (E : EquationSystem n) : 1 ≤ radius E := by
  induction E with
  | nil => exact Nat.le_refl 1
  | cons a E ih =>
    rw [radius]
    exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem linear_size (a : Effect n) (x : Vec n) (small : ∀ j, x j ≤ K) :
    (List.ofFn fun j => a j * (x j : Int)).sum.natAbs ≤
      (List.ofFn fun j => (a j).natAbs).sum * K := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ,List.sum_cons,Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le ..)
    exact Nat.add_le_add (by simp only [Int.natAbs_mul,Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (small 0))
      (ih (fun j => a j.succ) (fun j => x j.succ) (fun j => small j.succ))

theorem row_size (a : AffineTerm n) (x : Vec n) (small : ∀ j, x j ≤ K) (pos : 1 ≤ K) :
    (a.value x).natAbs ≤ weight a * K := by
  rw [weight,Nat.add_mul]
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (Nat.le_mul_of_pos_right _ pos)
    (linear_size _ _ small))

theorem hom_size (a : AffineTerm n) (x : Vec n) (small : ∀ j, x j ≤ K) :
    (a.homogeneous.value x).natAbs ≤ weight a * K := by
  simp only [AffineTerm.homogeneous,AffineTerm.value,affine,Int.zero_add,weight,Nat.add_mul]
  exact Nat.le_trans (linear_size _ _ small) (Nat.le_add_left ..)

theorem sum_size (ps : List (Vec n)) (h : ∀ p ∈ ps, ∀ i, p i ≤ K) (j : Fin n) :
    sumList ps j ≤ ps.length*K := by
  induction ps with
  | nil => simp [sumList]
  | cons p ps ih =>
    rw [sumList_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ K]
    exact Nat.add_le_add (h _ List.mem_cons_self _) (ih (fun p m => h p (List.mem_cons_of_mem _ m)))

theorem base_size {E : EquationSystem n} {a : AffineTerm n} {b x : Vec n} {ps : List (Vec n)}
    (stop : irreducible E a x b) (eq : a.value x = 0)
    (hb : E.holds b) (small : ∀ j, b j ≤ K) (pos : 1 ≤ K)
    (e : x = add b (sumList ps))
    (bounded : ∀ p ∈ ps, E.cycles.holds p ∧ p ≠ zero n ∧ ∀ j, p j ≤ K) :
    ∀ j, x j ≤ (2*(weight a*K)+1)*K := by
  obtain ⟨L,nd,len,ok⟩ := distinct stop eq hb (row_size a b small pos) e
    (fun p m => ⟨(bounded p m).1,(bounded p m).2.1,hom_size a p (bounded p m).2.2⟩)
  have short := interval nd (M := weight a*K) (fun z m => (ok z m).1)
  rw [len] at short
  intro j
  apply Nat.le_trans _ (Nat.mul_le_mul_right K short)
  rw [e,Nat.succ_mul,Nat.add_comm _ K]
  exact Nat.add_le_add (small j) (sum_size ps (fun p m => (bounded p m).2.2) _)

end AckermannBVASS.Small
