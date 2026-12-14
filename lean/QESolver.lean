import QESubst
namespace AckermannBVASS.QE

def roots (M : Nat) (a : LinearAtom (n+1)) : List (Sample n) :=
  (List.range ((a.term.coefficients 0).natAbs * M + 1)).flatMap fun (r : Nat) =>
    [root a r,root a (-(r:Int))]

def choices (p : QuantifierFree (n+1)) : List (Sample n) :=
  ((List.range (step p)).map fun i => ⟨.const n i,1⟩) ++ p.atoms.flatMap (roots (step p))

def eliminate (p : QuantifierFree (n+1)) : QuantifierFree n :=
  BooleanForm.any ((choices p).map (test p))

theorem eliminate_correct (p : QuantifierFree (n+1)) (x : Vec n) :
    (eliminate p).holds x ↔ ∃ y : Nat, p.holds (Fin.cases y x) := by
  unfold eliminate QuantifierFree.holds
  rw [BooleanForm.any_correct]
  constructor
  · rintro ⟨f,m,h⟩
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨_,y,_,ok⟩ := (test_correct ..).mp h
    exact ⟨y,ok⟩
  · rintro ⟨y,h⟩
    obtain ⟨z,t,l⟩ := boundary p x y h
    suffices g : ∃ s ∈ choices p, 0 < s.den ∧ s.term.value x = (s.den:Int)*z by
      obtain ⟨s,m,pos,e⟩ := g
      exact ⟨_,List.mem_map.mpr ⟨s,m,rfl⟩,(test_correct ..).mpr ⟨pos,z,e,t⟩⟩
    rcases l with l|⟨a,m,nz,le⟩
    · exact ⟨⟨.const n z,1⟩,List.mem_append_left _ (List.mem_map.mpr ⟨z,List.mem_range.mpr l,rfl⟩),
        Nat.zero_lt_one,by simp⟩
    let r := a.term.value (Fin.cases z x)
    refine ⟨root a r,List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,m,?_⟩),
      Int.natAbs_pos.mpr nz,root_correct a x z⟩
    refine List.mem_flatMap.mpr ⟨r.natAbs,List.mem_range.mpr (Nat.lt_succ_of_le le),?_⟩
    by_cases g : 0 ≤ r
    · exact List.mem_cons.mpr (.inl (congrArg (root a) (by omega)))
    · exact List.mem_cons.mpr (.inr (List.mem_cons.mpr (.inl (congrArg (root a) (by omega)))))

def solve : Presburger n → QuantifierFree n
  | .le a b => .atom ⟨⟨a,b⟩,.weak⟩
  | .equal a b => .atom ⟨⟨a,b⟩,.equal⟩
  | .congruent a b m => .atom ⟨⟨a,b⟩,.congruence m⟩
  | .and a b => .and (solve a) (solve b)
  | .or a b => .or (solve a) (solve b)
  | .not a => .not (solve a)
  | .existsNat a => eliminate (solve a)

theorem solve_correct (p : Presburger n) (x : Vec n) :
    (solve p).holds x ↔ p.holds x := by
  induction p with
  | le | equal | congruent => rfl
  | and a b ihA ihB => exact and_congr (ihA x) (ihB x)
  | or a b ihA ihB => exact or_congr (ihA x) (ihB x)
  | not a ih => exact not_congr (ih x)
  | existsNat p ih =>
    change (eliminate (solve p)).holds x ↔ ∃ y : Nat, p.holds (Fin.cases y x)
    rw [eliminate_correct]
    exact exists_congr (fun y => ih (Fin.cases y x))


def check (P : Presburger n) (x : Vec n) := (solve P).test x

theorem check_correct (P : Presburger n) (x : Vec n) :
    check P x = true ↔ P.holds x := (QuantifierFree.test_correct ..).trans (solve_correct ..)
end AckermannBVASS.QE
