import BridgeSearch
namespace AckermannBVASS.Joint
def funded {V : OrdinaryVASS d} {o : Fin V.states} (ports : List (PortVisit V.edge o))
    (eta c₀ : Effect d) (A D : Nat)
    (allowed : GroupRow d → Prop)
    (tails : TailEffect V.edge o V.generators eta) (lattice₀ : IntegerEffectSpan V.generators c₀)
    (latticeConnectors : IntegerEffectSpan V.generators (wordEffect (PortVisit.connectorWord ports)))
    (deposit : ∀ rs : List (GroupRow d), 0 < rs.length → 
      (∀ r ∈ rs, GroupRow.good ports eta A r ∧ allowed r) →
      ∃ w, EffectWalk V.edge o o w ∧ prefixSafe (fun _ => (D : Int)) w ∧
        wordEffect w = addEffect c₀ (intVec (sumList (rs.map GroupRow.excess)))) :
    {z : Nat × Nat // 0 < z.1 ∧
      ∀ rows : List (GroupRow d), z.1 ∣ rows.length →
        (∀ r ∈ rows, GroupRow.good ports eta A r ∧ allowed r) →
        ∀ x : Vec d, (∀ j, z.2 ≤ x j) → GroupRowsAt V.edge o rows x} := by
  let delta := negEffect (addEffect c₀ (wordEffect (PortVisit.connectorWord ports)))
  have inDelta : InEffectLattice V.generators delta := ((lattice₀.add latticeConnectors).neg).to_signed
  let P := pay V o tails inDelta
  let m := P.count
  let mPos := P.pos
  let pay := P.word
  have paid := P.walk
  have eq : wordEffect pay = addEffect delta (scaleEffect m eta) := P.effect
  let B := wordMagnitude pay + D + wordMagnitude (PortVisit.connectorWord ports)+m*A+edgeMagnitude c₀+1
  refine ⟨(m,B),mPos,?_⟩
  dsimp only
  intro rows multiple each z hz
  apply grouped_multiples m (fun r => GroupRow.good ports eta A r ∧ allowed r) _ rows multiple each
  intro rs size good
  obtain ⟨w,cycle,guards,eff⟩ := deposit rs (size ▸ mPos) good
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
end AckermannBVASS.Joint
