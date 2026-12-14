import SparseCycle
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension LinearBVASS
variable {T : Table D d q} {E B : Fin q → Fin q → Effect d → Prop}
  {p r t : Fin q} {x y : Vec d} {a b : Effect d}


def priced (E : Fin q → Fin q → Effect d → Prop) (K : Nat)
    (p r : Fin q) (a : Effect d) := E p r a ∧ ∀ i, a i ≤ (K : Int)

def highCut (C : Nat) := C*C + C*C + C + 1

structure Samples (T : Table D d q) (E : Fin q → Fin q → Effect d → Prop)
    (W A K : Nat) : Prop where
  valid : ∀ i j z, E i j z → Tail.edge T i j z
  lower : ∀ i j z, E i j z → ∀ l, -(W : Int) ≤ z l
  le : W ≤ A
  cap : A ≤ K
  low : ∀ i j z, E i j z → ∃ b, priced E A i j b
  high : ∀ i j z, E i j z → ∀ l, (K : Int) < z l →
    ∃ b, priced E A i j b ∧ ((q*W : Nat) : Int) < b l
  modular : ∀ i j z, E i j z → ∀ l, (K : Int) < z l →
    ∀ m : Int, 0 < m → m ≤ (((q+1)*A : Nat) : Int) →
    ∃ v, priced E K i j v ∧ (highCut ((q+1)*A) : Int) ≤ v l ∧ ∃ n : Nat, z l = v l + n*m

theorem restrict_exec (h : Executes E p r x y)
    (inc : ∀ i j z, E i j z → B i j z) : Executes B p r x y := by
  obtain ⟨w,g,tr⟩ := h
  exact ⟨w,g.mono inc,tr⟩

theorem compress_step (rank : Bound T 1) (s : Samples T E W A K)
    (e : E p r a) (eq : ∀ i, intVec y i = intVec x i + a i)
    (ret : ∃ z, Executes E r p y z) : Executes (priced E K) p r x y := by
  by_cases ok : ∀ i, a i ≤ (K : Int)
  · exact ⟨[a],.cons ⟨e,ok⟩ .nil,.cons (fun _ => Int.natCast_nonneg _) (by
      rw [show addEffect (intVec x) a = intVec y from (funext eq).symm]
      exact .nil (fun _ => Int.natCast_nonneg _))⟩
  obtain ⟨j,hj⟩ := Classical.not_forall.mp ok
  have large : (K : Int) < a j := by omega
  obtain ⟨b,g,hb⟩ := s.high _ _ _ e j large
  obtain ⟨z,hz⟩ := ret
  obtain ⟨u,len,go⟩ := visited_path hz s.low
  have path := go.mono (fun _ _ _ h => h.1)
  have bd (i j a) (h : priced E A i j a) (k) := And.intro (s.lower i j a h.1 k) (h.2 k)
  let C := (q+1)*A
  have law : u.length*W ≤ q*W := Nat.mul_le_mul_right W len
  have lac : u.length*A + A ≤ C := by
    unfold C; rw [Nat.succ_mul]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _
  have lw : W ≤ A := s.le
  have ll := Nat.mul_le_mul_left u.length lw
  have pos : 0 < wordEffect (u++[b]) j := by
    rw [close_sum]; have := sparse_magnitude path bd j; omega
  have cap : wordEffect (u++[b]) j ≤ (C : Int) := by
    rw [close_sum]; have := sparse_magnitude path bd j; have := g.2 j; omega
  obtain ⟨v,rep,big,n,gap⟩ := s.modular _ _ _ e j large _ pos cap
  have more (i j a) (h : priced E A i j a) : priced E K i j a :=
    ⟨h.1, fun k => Int.le_trans (h.2 k) (Int.ofNat_le.mpr s.cap)⟩
  refine replace_cycle rank (fun i j z h => s.valid i j z h.1) (s.valid _ _ _ e) eq
    (go.mono (fun i j a h => ⟨more _ _ _ h.1, by
      obtain ⟨z,u⟩ := h.2; exact ⟨z,restrict_exec u s.valid⟩⟩))
    ⟨z,restrict_exec hz s.valid⟩ (more _ _ _ g) rep ?_ ?_ pos cap ?_ gap
  · intro l t eq i
    obtain ⟨_,h,_⟩ := (path.append (.cons g .nil)).split_at_length l t eq
    have len' := congrArg List.length eq
    simp only [List.length_append,List.length_cons,List.length_nil] at len'
    have := Nat.mul_le_mul (show l.length ≤ q+1 by omega) lw
    have := sparse_magnitude h bd i
    unfold C at *
    omega
  · intro i
    have := sparse_magnitude path bd i
    have := s.lower _ _ _ rep.1 i
    omega
  have := sparse_magnitude path bd j
  change (highCut C : Int) ≤ v j at big
  simp only [highCut,Int.natCast_add,Int.natCast_mul,Int.natCast_one] at big
  omega

end AckermannBVASS.Joint.Effective.Geometric
