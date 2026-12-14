import AckermannBVASS.PresburgerElimination
namespace AckermannBVASS.QE

def modulus (a : LinearAtom n) :=
  match a.kind with
  | .congruence (m+1) => m+1
  | _ => 1

theorem mod_pos (a : LinearAtom n) : 0 < modulus a := by unfold modulus; split <;> omega

def periods (p : QuantifierFree n) := (p.atoms.map modulus).eraseDups
def step (p : QuantifierFree n) := (periods p).prod

theorem positive (p : QuantifierFree n) : 0 < step p := by
  apply nat_prod_positive
  intro i m
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
  exact mod_pos _

theorem mod_dvd {p : QuantifierFree n} (m : a ∈ p.atoms) :
    (modulus a : Int) ∣ (step p : Int) := by
  have g : modulus a ∣ step p :=
    nat_dvd_prod (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,m,rfl⟩))
  obtain ⟨k,h⟩ := g
  exact ⟨k,by exact_mod_cast h⟩

theorem far {a : LinearAtom n} {s t : Int}
    (d : (modulus a : Int) ∣ s-t) (g : (s-t).natAbs < s.natAbs) :
    a.kind.holds s ↔ a.kind.holds t := by
  cases e : a.kind with
  | weak | equal => simp only [LinearKind.holds]; omega
  | congruence k =>
    cases k with
    | zero => simp only [LinearKind.holds,Int.natCast_zero,Int.zero_dvd]; omega
    | succ k =>
      have diff : ((k+1:Nat):Int) ∣ s-t := by simpa only [modulus,e] using d
      simp only [LinearKind.holds]
      exact ⟨fun h => by have r := Int.dvd_sub h diff; rwa [show s-(s-t) = t by omega] at r,
        fun h => by have r := Int.dvd_add diff h; simpa using r⟩

def Near (a : LinearAtom (n+1)) (x : Vec n) (y M : Nat) :=
  a.term.coefficients 0 ≠ 0 ∧
    (a.term.value (Fin.cases y x)).natAbs ≤ (a.term.coefficients 0).natAbs * M

theorem stable (p : QuantifierFree (n+1)) (x : Vec n) (y : Nat) (l : step p ≤ y)
    (h : ∀ a ∈ p.atoms, ¬ Near a x y (step p)) :
    p.holds (Fin.cases y x) ↔ p.holds (Fin.cases (y-step p) x) := by
  apply BooleanForm.holds_congr
  intro a m
  let s := a.term.value (Fin.cases y x)
  let t := a.term.value (Fin.cases (y-step p) x)
  have diff : s-t = a.term.coefficients 0 * step p := by
    unfold s t
    rw [AffineTerm.value_head_tail,AffineTerm.value_head_tail,Int.natCast_sub l,Int.mul_sub]
    omega
  change a.kind.holds s ↔ a.kind.holds t
  by_cases z : a.term.coefficients 0 = 0
  · rw [z,Int.zero_mul] at diff
    rw [Int.sub_eq_zero.mp diff]
  apply far (a := a)
  · rw [diff]
    obtain ⟨v,e⟩ := mod_dvd m
    rw [e,Int.mul_left_comm]
    exact ⟨_,rfl⟩
  · rw [diff,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.lt_of_not_ge (fun le => h a m ⟨z,le⟩)

theorem boundary (p : QuantifierFree (n+1)) (x : Vec n) (y : Nat)
    (h : p.holds (Fin.cases y x)) :
    ∃ z, p.holds (Fin.cases z x) ∧ (z < step p ∨ ∃ a ∈ p.atoms, Near a x z (step p)) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases e : ∃ a ∈ p.atoms, Near a x y (step p)
    · exact ⟨y,h,.inr e⟩
    by_cases l : y < step p
    · exact ⟨y,h,.inl l⟩
    have := positive p
    exact ih (y-step p) (by omega) ((stable p x y (by omega)
      (fun a m g => e ⟨a,m,g⟩)).mp h)
end AckermannBVASS.QE
