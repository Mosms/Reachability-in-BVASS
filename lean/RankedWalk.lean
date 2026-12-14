import Components
import AckermannBVASS.Grouping

namespace AckermannBVASS.Batch
open Rank

def edge (G : Grammar Q d) (h : Nat) (p r : Q) (a : Effect d) :=
  G.unary p r a ∨ ∃ q b y, (G.pair p q r b ∨ G.pair q p r b) ∧
    AtMost G h q y ∧ a = addEffect b (intVec y)

variable {G : Grammar Q d}

theorem raise (le : h ≤ k) (t : EffectWalk (edge G h) p r w) :
    EffectWalk (edge G k) p r w := by
  induction t with
  | nil => exact .nil
  | cons e _ ih =>
    refine .cons ?_ ih
    rcases e with u | ⟨q,b,y,pair,side,rfl⟩
    · exact .inl u
    · exact .inr ⟨q,b,y,pair,side.weaken le,rfl⟩

theorem append (run : AtMost G (h+1) p x) (path : Executes (edge G h) p r x z) :
    AtMost G (h+1) r z := by
  obtain ⟨w,walk,tr⟩ := path
  induction walk generalizing x with
  | nil =>
    have eq : intVec z = intVec x := by
      funext j
      simpa [wordEffect,addEffect] using congrFun tr.output j
    rwa [intVec_injective eq]
  | @cons p q a r w e _ ih =>
    cases tr with
    | cons _ rest =>
      let v : Vec d := fun j => (addEffect (intVec x) a j).toNat
      have eq : intVec v = addEffect (intVec x) a :=
        funext fun j => Int.toNat_of_nonneg (rest.start_nonneg j)
      apply ih (x := v) _ (eq.symm ▸ rest)
      rcases e with u | ⟨s,b,y,pair,side,rfl⟩
      · exact .one u run (congrFun eq)
      · refine .two pair run side (fun j => ?_)
        have := congrFun eq j
        simp only [intVec,addEffect] at this
        omega

def portsAt (ports : List (PortVisit (edge G 0) p)) (h : Nat) : List (PortVisit (edge G h) p) :=
  ports.map fun c => ⟨c.state,c.there,c.back,raise (Nat.zero_le _) c.outbound,
    raise (Nat.zero_le _) c.inbound⟩

theorem connectors (ports : List (PortVisit (edge G 0) p)) (h : Nat) :
    PortVisit.connectorWord (portsAt ports h) = PortVisit.connectorWord ports := by
  simp [portsAt,PortVisit.connectorWord,List.flatMap_map]

theorem fixedGroup (ports : List (PortVisit (edge G 0) p))
    (eta c : Effect d) (A D m₀ : Nat) (m : Nat) (mp : 0 < m) (div : m₀ ∣ m)
    (allowed : Nat → GroupRow d → Prop)
    (pay : List (Effect d)) (paid : EffectWalk (edge G 0) p p pay)
    (eq : wordEffect pay = addEffect (negEffect (addEffect c (wordEffect
      (PortVisit.connectorWord ports)))) (scaleEffect m eta))
    (deposit : ∀ h (rs : List (GroupRow d)), 0 < rs.length → m₀ ∣ rs.length →
      (∀ r ∈ rs, GroupRow.good (portsAt ports h) eta A r ∧ allowed h r) →
      ∃ w, EffectWalk (edge G h) p p w ∧ prefixSafe (fun _ => (D : Int)) w ∧
        wordEffect w = addEffect c (intVec (sumList (rs.map GroupRow.excess)))) :
    let B := wordMagnitude pay + D + wordMagnitude (PortVisit.connectorWord ports)+m*A+edgeMagnitude c+1
    ∀ h (rows : List (GroupRow d)), m ∣ rows.length →
      (∀ r ∈ rows, GroupRow.good (portsAt ports h) eta A r ∧ allowed h r) →
      ∀ z : Vec d, (∀ j, B ≤ z j) → GroupRowsAt (edge G h) p rows z := by
  intro B h rows multiple each z hz
  apply grouped_multiples m (fun r => GroupRow.good (portsAt ports h) eta A r ∧ allowed h r)
    _ rows multiple each
  intro rs len good
  obtain ⟨w,cycle,guards,eff⟩ := deposit h rs (len ▸ mp) (len ▸ div) good
  refine executes_port_group (portsAt ports h) rs eta c pay w A D
    (raise (Nat.zero_le _) paid) cycle (fun r hr => (good r hr).1.1)
    (fun r hr => (good r hr).1.2.1) (fun r hr => (good r hr).1.2.2) guards eff ?_ z ?_ ?_
  · intro j
    have e := congrFun eq j
    simp only [negEffect,addEffect,scaleEffect] at e
    rw [len,connectors]
    omega
  · intro j
    have := hz j
    dsimp [B] at this
    omega
  · intro j
    have sizeZ := hz j
    have pa := wordEffect_abs_le pay j
    have pe := Int.le_natAbs (a := -(wordEffect pay j))
    rw [Int.natAbs_neg] at pe
    have ca := edge_abs_le c j
    have ce := Int.le_natAbs (a := -(c j))
    rw [Int.natAbs_neg] at ce
    dsimp [B] at sizeZ
    replace sizeZ : ((wordMagnitude pay + D + wordMagnitude (PortVisit.connectorWord ports)+m*A+
      edgeMagnitude c+1 : Nat) : Int) ≤ (z j : Int) := by exact_mod_cast sizeZ
    simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at sizeZ
    rw [len,connectors]
    omega

theorem uniform {H : Fin k → Effect d} (ports : List (PortVisit (edge G 0) p))
    (eta c : Effect d) (A D m₀ : Nat) (pos : 0 < m₀)
    (allowed : Nat → GroupRow d → Prop)
    (tails : TailEffect (edge G 0) p H eta) (lat : IntegerEffectSpan H c)
    (links : IntegerEffectSpan H (wordEffect (PortVisit.connectorWord ports)))
    (deposit : ∀ h (rs : List (GroupRow d)), 0 < rs.length → m₀ ∣ rs.length →
      (∀ r ∈ rs, GroupRow.good (portsAt ports h) eta A r ∧ allowed h r) →
      ∃ w, EffectWalk (edge G h) p p w ∧ prefixSafe (fun _ => (D : Int)) w ∧
        wordEffect w = addEffect c (intVec (sumList (rs.map GroupRow.excess)))) :
    ∃ m B : Nat, 0 < m ∧ ∀ h (rows : List (GroupRow d)), m ∣ rows.length →
      (∀ r ∈ rows, GroupRow.good (portsAt ports h) eta A r ∧ allowed h r) →
      ∀ z : Vec d, (∀ j, B ≤ z j) → GroupRowsAt (edge G h) p rows z := by
  let delta := negEffect (addEffect c (wordEffect (PortVisit.connectorWord ports)))
  obtain ⟨N,hN⟩ := tails delta ((lat.add links).neg).to_signed
  let m := m₀*(N+1)
  have mp : 0 < m := Nat.mul_pos pos (Nat.zero_lt_succ _)
  have div : m₀ ∣ m := ⟨_,rfl⟩
  have big : N ≤ m := by
    have lo := Nat.mul_le_mul_right (N+1) (show 1 ≤ m₀ from pos)
    simp only [Nat.one_mul] at lo
    exact Nat.le_trans (Nat.le_succ _) lo
  obtain ⟨pay,paid,eq⟩ := hN m big
  exact ⟨m,_,mp,fixedGroup ports eta c A D m₀ m mp div allowed pay paid eq deposit⟩

end AckermannBVASS.Batch
