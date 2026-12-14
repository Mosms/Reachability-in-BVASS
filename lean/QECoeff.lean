import QESolver
namespace AckermannBVASS.QE

def Fits (B C : Nat) (a : LinearAtom n) :=
  modulus a ≤ B ∧ (∀ i, (a.term.coefficients i).natAbs ≤ B) ∧ a.term.constant.natAbs ≤ C
def Bounded (B C : Nat) (p : QuantifierFree n) := ∀ a ∈ p.atoms, Fits B C a
def Good (B C : Nat) (s : Sample n) :=
  s.den ≤ B ∧ (∀ i, (s.term.coefficients i).natAbs ≤ B) ∧ s.term.constant.natAbs ≤ C

theorem root_good {a : LinearAtom (n+1)} (f : Fits B C a) {r : Int} (le : r.natAbs ≤ K) :
    Good B (C+K) (root a r) := by
  refine ⟨f.2.1 _,?_,?_⟩
  · intro i
    unfold root
    dsimp only
    split <;> simpa [AffineTerm.scale,AffineTerm.add,AffineTerm.const,AffineTerm.tail]
      using f.2.1 i.succ
  · have t : (-a.term.constant + r).natAbs ≤ C+K :=
      Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (by simpa using f.2.2) le)
    unfold root
    dsimp only
    split <;> simpa [AffineTerm.scale,AffineTerm.add,AffineTerm.const,AffineTerm.tail] using t

theorem choice_good {p : QuantifierFree (n+1)} (h : Bounded B C p) (pos : 0 < B)
    (m : s ∈ choices p) : Good B (C+B*step p) s := by
  rcases List.mem_append.mp m with g|g
  · obtain ⟨i,l,rfl⟩ := List.mem_map.mp g
    refine ⟨pos,fun _ => Nat.zero_le _,?_⟩
    have e := Nat.mul_le_mul_right (step p) pos
    rw [Nat.one_mul] at e
    have := List.mem_range.mp l
    simp [AffineTerm.const]; omega
  · obtain ⟨a,l,g⟩ := List.mem_flatMap.mp g
    obtain ⟨i,u,g⟩ := List.mem_flatMap.mp g
    have le := Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp u))
      (Nat.mul_le_mul_right (step p) ((h a l).2.1 0))
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with rfl|rfl <;> apply root_good (h a l) <;> simpa using le

def next (B : Nat) := B*B+B*B
def larger (B C : Nat) := B*C+B*C

theorem sub_fits {a : LinearAtom (n+1)} {s : Sample n}
    (f : Fits B C a) (g : Good B D s) (le : C ≤ D) (pos : 0 < B) :
    Fits (next B) (larger B D) (s.sub a) := by
  have bb : B ≤ B*B := by simpa using Nat.mul_le_mul_left B pos
  have l := f.1
  refine ⟨?_,?_,?_⟩
  · have dn := g.1
    simp only [modulus,Sample.sub] at l ⊢
    apply Nat.le_trans _ (Nat.le_add_right ..)
    cases e : a.kind with
    | weak | equal => exact Nat.le_trans pos bb
    | congruence m =>
      cases m with
      | zero => exact Nat.le_trans pos bb
      | succ m =>
        simp only [LinearKind.scale]
        have k := Nat.mul_le_mul dn (show m+1 ≤ B by rw [e] at l; exact l)
        split
        · rename_i t eq; exact Nat.le_trans (Nat.le_of_eq (LinearKind.congruence.inj eq.symm)) k
        · exact Nat.le_trans pos bb
  · intro i
    apply Nat.le_trans (Int.natAbs_add_le ..)
    simp only [AffineTerm.scale,AffineTerm.tail,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul (f.2.1 _) (g.2.1 _)) (Nat.mul_le_mul g.1 (f.2.1 _))
  · apply Nat.le_trans (Int.natAbs_add_le ..)
    simp only [AffineTerm.scale,AffineTerm.tail,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul (f.2.1 _) g.2.2) (Nat.mul_le_mul g.1 (Nat.le_trans f.2.2 le))
end AckermannBVASS.QE
