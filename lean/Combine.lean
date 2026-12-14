import RankedWalk

namespace AckermannBVASS.Batch
open Rank

variable {G : Grammar Q d}

def Anchor (G : Grammar Q d) (p : Q) (b s : Vec d) :=
  ∀ B : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ z : Vec d, (∀ j, B ≤ z j) ∧
    AtMost G 1 p z ∧ Executes (edge G 0) p p z (add b (nsmul n s))

def Good (b s y : Vec d) (r : GroupRow d) :=
  r.input = zero d ∧ y = add (add b s) r.output

theorem chooseRows (b s : Vec d) (ys : List (Vec d)) (ok : GroupRow d → Prop)
    (choice : ∀ y ∈ ys, ∃ r, ok r ∧ Good b s y r) :
    ∃ rows : List (GroupRow d), rows.length = ys.length ∧ (∀ r ∈ rows, ok r) ∧
      sumList (rows.map GroupRow.input) = zero d ∧
      aggregate b ys = add (add b (nsmul ys.length s)) (sumList (rows.map GroupRow.output)) := by
  induction ys with
  | nil =>
    refine ⟨[],rfl,by simp,?_,?_⟩ <;>
      funext j <;> simp [sumList,zero,aggregate,add,nsmul]
  | cons y ys ih =>
    obtain ⟨r,hr,hi,rfl⟩ := choice y List.mem_cons_self
    obtain ⟨rs,len,all,h0,eq⟩ := ih (fun y h => choice y (List.mem_cons_of_mem _ h))
    refine ⟨r::rs,by simp [len],?_,?_,?_⟩
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | mem
      · exact hr
      · exact all t mem
    · funext j
      have := congrFun h0 j
      simp [sumList,hi,zero] at this ⊢
      exact this
    · funext j
      have := congrFun eq j
      simp [aggregate,add,nsmul,sumList,subtract,Nat.succ_mul] at this ⊢
      omega

theorem atMultiple {p : Q} {b s : Vec d} 
    (ok : Nat → GroupRow d → Prop) (m B : Nat) (M : Nat) (div : m ∣ M)
    (anchor : ∃ z : Vec d, (∀ j, B ≤ z j) ∧ AtMost G 1 p z ∧
      Executes (edge G 0) p p z (add b (nsmul M s)))
    (group : ∀ h (rows : List (GroupRow d)), m ∣ rows.length →
      (∀ r ∈ rows, ok h r) → ∀ z : Vec d, (∀ j, B ≤ z j) →
        GroupRowsAt (edge G h) p rows z) :
    ∀ h (ys : List (Vec d)), 1 ≤ h → ys.length = M →
      (∀ y ∈ ys, ∃ r, ok (h-1) r ∧ Good b s y r) → AtMost G h p (aggregate b ys) := by
  rintro (_|h) ys hp len choices
  · omega
  obtain ⟨rs,l,each,none,eq⟩ := chooseRows b s ys (ok h) choices
  obtain ⟨z,large,init,w,walk,tr⟩ := anchor
  have loop := group h rs (by rw [l,len]; exact div) each z large
  unfold GroupRowsAt at loop
  rw [none,show add z (zero d) = z by funext j; simp [add,zero]] at loop
  have ending : Executes (edge G h) p p z (add b (nsmul ys.length s)) :=
    by rw [len]; exact ⟨w,raise (Nat.zero_le _) walk,tr⟩
  rw [eq]
  exact append (append (init.weaken (by omega : 1 ≤ h+1)) loop)
    (ending.translate (sumList (rs.map GroupRow.output)))

theorem combine {p : Q} {b s : Vec d} (anchor : Anchor G p b s)
    (ok : Nat → GroupRow d → Prop) (m B : Nat) (pos : 0 < m)
    (group : ∀ h (rows : List (GroupRow d)), m ∣ rows.length →
      (∀ r ∈ rows, ok h r) → ∀ z : Vec d, (∀ j, B ≤ z j) →
        GroupRowsAt (edge G h) p rows z) :
    ∃ M : Nat, 2 ≤ M ∧ ∀ h (ys : List (Vec d)), 1 ≤ h → ys.length = M →
      (∀ y ∈ ys, ∃ r, ok (h-1) r ∧ Good b s y r) → AtMost G h p (aggregate b ys) := by
  obtain ⟨N,tail⟩ := anchor B
  have ge := Nat.mul_le_mul_right (N+2) (show 1 ≤ m from pos)
  rw [Nat.one_mul] at ge
  refine ⟨m*(N+2),by omega,?_⟩
  exact atMultiple ok m B _ (Nat.dvd_mul_right ..) (tail _ (by omega)) group

structure Data (G : Grammar Q d) (p : Q) (b s : Vec d) where
  base : AtMost G 0 p b
  ports : List (PortVisit (edge G 0) p)
  eta : Effect d
  offset : Effect d
  A : Nat
  D : Nat
  modulus : Nat
  pos : 0 < modulus
  count : Nat
  H : Fin count → Effect d
  lat : IntegerEffectSpan H offset
  links : IntegerEffectSpan H (wordEffect (PortVisit.connectorWord ports))
  allowed : Nat → GroupRow d → Prop
  deposit : ∀ h (rs : List (GroupRow d)), 0 < rs.length → modulus ∣ rs.length →
    (∀ r ∈ rs, GroupRow.good (portsAt ports h) eta A r ∧ allowed h r) →
    ∃ w, EffectWalk (edge G h) p p w ∧ prefixSafe (fun _ => (D : Int)) w ∧
      wordEffect w = addEffect offset (intVec (sumList (rs.map GroupRow.excess)))
  member : Nat → Vec d → Prop
  row : ∀ h y, member h y → ∀ k, h ≤ k+1 → ∃ r,
    (GroupRow.good (portsAt ports k) eta A r ∧ allowed k r) ∧ Good b s y r

theorem colour {p : Q} {b s : Vec d} (C : Data G p b s)
    (anchor : Anchor G p b s) (tail : TailEffect (edge G 0) p C.H C.eta) :
    ∃ c : Ranked G, c.state = p ∧ c.base = b ∧ c.witness = C.member := by
  obtain ⟨m,B,pos,group⟩ := uniform C.ports C.eta C.offset C.A C.D C.modulus C.pos
    C.allowed tail C.lat C.links C.deposit
  obtain ⟨M,large,combineAt⟩ := combine anchor
    (fun h r => GroupRow.good (portsAt C.ports h) C.eta C.A r ∧ C.allowed h r) m B pos group
  refine ⟨⟨p,b,M,large,C.base,C.member,?_,?_⟩,rfl,rfl,rfl⟩
  · intro k y mem
    obtain ⟨r,_,_,rfl⟩ := C.row k y mem k (by omega)
    intro j
    simp [add]
    omega
  · intro h ys hp len all
    apply combineAt h ys hp len
    intro y hy
    obtain ⟨k,le,mem⟩ := all y hy
    exact C.row k y mem (h-1) (by omega)

end AckermannBVASS.Batch
