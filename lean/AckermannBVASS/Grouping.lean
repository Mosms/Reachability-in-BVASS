import AckermannBVASS.PortGroups
import AckermannBVASS.EventualEffects

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

def GroupRowsAt (E : Q → Q → Effect d → Prop) (o : Q) (rows : List (GroupRow d))
    (z : Vec d) : Prop :=
  Executes E o o (add z (sumList (rows.map GroupRow.input)))
    (add z (sumList (rows.map GroupRow.output)))

theorem GroupRowsAt.append {E : Q → Q → Effect d → Prop} {o : Q}
    {a b : List (GroupRow d)} {z : Vec d}
    (first : GroupRowsAt E o a z) (tail : GroupRowsAt E o b z) :
    GroupRowsAt E o (a++b) z := by
  let x := sumList (a.map GroupRow.input)
  let y := sumList (a.map GroupRow.output)
  let u := sumList (b.map GroupRow.input)
  let v := sumList (b.map GroupRow.output)
  have ft := Executes.translate first u
  have tt := Executes.translate tail y
  have mid : add (add z u) y = add (add z y) u := by
    funext j
    simp only [add]
    omega
  rw [mid] at tt
  have full := ft.append tt
  have eq (l r : Vec d) : add (add z l) r = add z (add l r) := by
    funext j
    simp [add,Nat.add_assoc]
  change Executes E o o (add (add z x) u) (add (add z v) y) at full
  rw [eq,eq] at full
  have comm : add v y = add y v := by
    funext j
    simp [add,Nat.add_comm]
  rw [comm] at full
  simpa [GroupRowsAt,List.map_append,sumList_append,x,y,u,v] using full

theorem grouped_multiples {E : Q → Q → Effect d → Prop} {o : Q} {z : Vec d}
    (m : Nat) (good : GroupRow d → Prop)
    (blocks : ∀ rs : List (GroupRow d), rs.length = m →
      (∀ r ∈ rs, good r) → GroupRowsAt E o rs z)
    (rows : List (GroupRow d)) (multiple : m ∣ rows.length) (each : ∀ r ∈ rows, good r) :
    GroupRowsAt E o rows z := by
  obtain ⟨n,hn⟩ := multiple
  induction n generalizing rows with
  | zero =>
    have eq : rows.length = 0 := by simpa using hn
    have nil := List.length_eq_zero_iff.mp eq
    subst rows
    exact ⟨[],.nil,.nil (fun j => Int.natCast_nonneg _)⟩
  | succ n ih =>
    let a := rows.take m
    let b := rows.drop m
    have len : m ≤ rows.length := by rw [hn,Nat.mul_succ]; omega
    have split : a++b = rows := List.take_append_drop _ _
    have sizeA : a.length = m := List.length_take_of_le len
    have sizeB : b.length = m*n := by
      simp [b,hn,Nat.mul_succ]
    have holdA : ∀ r ∈ a, good r := by
      intro r hr
      exact each r (split ▸ List.mem_append_left b hr)
    have holdB : ∀ r ∈ b, good r := by
      intro r hr
      exact each r (split ▸ List.mem_append_right a hr)
    exact split ▸ (blocks a sizeA holdA).append (ih b holdB sizeB)

def GroupRow.good {E : Q → Q → Effect d → Prop} {o : Q}
    (ports : List (PortVisit E o)) (eta : Effect d) (A : Nat) (r : GroupRow d) : Prop :=
  PortVisit.accommodates ports r.columns ∧ prefixSafe (r.entry A) r.columns.flatten ∧ r.satisfies eta

/-- Lemma 4.2 at the effect-walk interface. The compensation is a single
    closed walk chosen once for the modulus. The bound is uniform in the row
    words and the deposit is supplied by a witness for each group. -/
theorem grouping_under_row_constraint {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} (ports : List (PortVisit E o))
    (eta c₀ : Effect d) (A D m₀ : Nat) (m₀pos : 0 < m₀)
    (allowed : GroupRow d → Prop)
    (tails : TailEffect E o H eta) (lattice₀ : IntegerEffectSpan H c₀)
    (latticeConnectors : IntegerEffectSpan H (wordEffect (PortVisit.connectorWord ports)))
    (deposit : ∀ rs : List (GroupRow d), 0 < rs.length → m₀ ∣ rs.length →
      (∀ r ∈ rs, GroupRow.good ports eta A r ∧ allowed r) →
      ∃ w, EffectWalk E o o w ∧ prefixSafe (fun _ => (D : Int)) w ∧
        wordEffect w = addEffect c₀ (intVec (sumList (rs.map GroupRow.excess)))) :
    ∃ m B : Nat, 0 < m ∧ 0 < B ∧ m₀ ∣ m ∧
      ∀ rows : List (GroupRow d), m ∣ rows.length →
        (∀ r ∈ rows, GroupRow.good ports eta A r ∧ allowed r) →
        ∀ z : Vec d, (∀ j, B ≤ z j) → GroupRowsAt E o rows z := by
  let delta := negEffect (addEffect c₀ (wordEffect (PortVisit.connectorWord ports)))
  have inDelta : InEffectLattice H delta := ((lattice₀.add latticeConnectors).neg).to_signed
  obtain ⟨N,hN⟩ := tails delta inDelta
  let m := m₀*(N+1)
  have mPos : 0 < m := Nat.mul_pos m₀pos (Nat.zero_lt_succ _)
  have mDiv : m₀ ∣ m := ⟨_,rfl⟩
  have big : N ≤ m := by
    have mo : 1 ≤ m₀ := m₀pos
    have lo := Nat.mul_le_mul_right (N+1) mo
    simp only [Nat.one_mul] at lo
    exact Nat.le_trans (Nat.le_succ _) lo
  obtain ⟨pay,paid,eq⟩ := hN m big
  let B := wordMagnitude pay + D + wordMagnitude (PortVisit.connectorWord ports)+m*A+edgeMagnitude c₀+1
  refine ⟨m,B,mPos,Nat.zero_lt_succ _,mDiv,fun rows multiple each z hz => ?_⟩
  apply grouped_multiples m (fun r => GroupRow.good ports eta A r ∧ allowed r) _ rows multiple each
  intro rs size good
  obtain ⟨w,cycle,guards,eff⟩ := deposit rs (size ▸ mPos) (size ▸ mDiv) good
  refine executes_port_group ports rs eta c₀ pay w A D paid cycle
    (fun r hr => (good r hr).1.1) (fun r hr => (good r hr).1.2.1) (fun r hr => (good r hr).1.2.2)
    guards eff ?_ z ?_ ?_
  · intro j
    have h := congrFun eq j
    simp only [delta,negEffect,addEffect,scaleEffect] at h
    rw [size]
    omega
  · intro j
    have size := hz j
    dsimp [B] at size
    omega
  · intro j
    have sizeZ := hz j
    have pa := wordEffect_abs_le pay j
    have pe := Int.le_natAbs (a := -(wordEffect pay j))
    rw [Int.natAbs_neg] at pe
    have ca := edge_abs_le c₀ j
    have ce := Int.le_natAbs (a := -(c₀ j))
    rw [Int.natAbs_neg] at ce
    dsimp [B] at sizeZ
    replace sizeZ : ((wordMagnitude pay + D + wordMagnitude (PortVisit.connectorWord ports)+m*A+
      edgeMagnitude c₀+1 : Nat) : Int) ≤ (z j : Int) := by exact_mod_cast sizeZ
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at sizeZ
    rw [size]
    omega

theorem grouping_with_uniform_buffer {E : Q → Q → Effect d → Prop} {o : Q}
    {H : Fin k → Effect d} (ports : List (PortVisit E o))
    (eta c₀ : Effect d) (A D m₀ : Nat) (m₀pos : 0 < m₀)
    (tails : TailEffect E o H eta) (lattice₀ : IntegerEffectSpan H c₀)
    (latticeConnectors : IntegerEffectSpan H (wordEffect (PortVisit.connectorWord ports)))
    (deposit : ∀ rs : List (GroupRow d), 0 < rs.length → m₀ ∣ rs.length →
      (∀ r ∈ rs, GroupRow.good ports eta A r) →
      ∃ w, EffectWalk E o o w ∧ prefixSafe (fun _ => (D : Int)) w ∧
        wordEffect w = addEffect c₀ (intVec (sumList (rs.map GroupRow.excess)))) :
    ∃ m B : Nat, 0 < m ∧ 0 < B ∧ m₀ ∣ m ∧
      ∀ rows : List (GroupRow d), m ∣ rows.length →
        (∀ r ∈ rows, GroupRow.good ports eta A r) →
        ∀ z : Vec d, (∀ j, B ≤ z j) → GroupRowsAt E o rows z := by
  have p := grouping_under_row_constraint ports eta c₀ A D m₀ m₀pos (fun _ => True)
    tails lattice₀ latticeConnectors (fun rs pos dvd good =>
      deposit rs pos dvd (fun r hr => (good r hr).1))
  simpa only [and_true] using p

end AckermannBVASS
