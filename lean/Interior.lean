import Combine

namespace AckermannBVASS.Batch
open Rank Relations Trees Rows Pipeline

variable {G : Grammar Q d} {p : Q} {b s : Vec d}

/-- A single payment word and a single sufficiently high anchor suffice.
    Their witnesses need not be evaluated when compiling the formula. -/
structure Payment (C : Data G p b s) where
  m : Nat
  positive : 0 < m
  div : C.modulus ∣ m
  word : List (Effect d)
  walk : EffectWalk (edge G 0) p p word
  effect : wordEffect word = addEffect (negEffect (addEffect C.offset (wordEffect
    (PortVisit.connectorWord C.ports)))) (scaleEffect m C.eta)

def Payment.buffer {C : Data G p b s} (P : Payment C) :=
  wordMagnitude P.word + C.D + wordMagnitude (PortVisit.connectorWord C.ports) +
    P.m*C.A + edgeMagnitude C.offset + 1

structure Certificate (C : Data G p b s) extends Payment C where
  M : Nat
  large : 2 ≤ M
  multiple : m ∣ M
  high : ∃ z : Vec d, (∀ j, toPayment.buffer ≤ z j) ∧ AtMost G 1 p z ∧
    Executes (edge G 0) p p z (add b (nsmul M s))

theorem certificate_exists (C : Data G p b s)
    (anchor : Anchor G p b s) (tail : TailEffect (edge G 0) p C.H C.eta) : Nonempty (Certificate C) := by
  let delta := negEffect (addEffect C.offset (wordEffect (PortVisit.connectorWord C.ports)))
  obtain ⟨N,hN⟩ := tail delta ((C.lat.add C.links).neg).to_signed
  let m := C.modulus*(N+1)
  have ge := Nat.mul_le_mul_right (N+1) (show 1 ≤ C.modulus from C.pos)
  rw [Nat.one_mul] at ge
  obtain ⟨w,hw,e⟩ := hN m (by unfold m; omega)
  let P : Payment C := ⟨m,by unfold m; omega,Nat.dvd_mul_right ..,w,hw,e⟩
  obtain ⟨k,tail⟩ := anchor P.buffer
  have h := Nat.mul_le_mul_right (k+2) (show 1 ≤ P.m from P.positive)
  rw [Nat.one_mul] at h
  exact ⟨⟨P,P.m*(k+2),by omega,Nat.dvd_mul_right ..,tail _ (by omega)⟩⟩

def ranked (C : Data G p b s) (R : Certificate C) : Ranked G where
  state := p
  base := b
  modulus := R.M
  large := R.large
  valid := C.base
  witness := C.member
  lower k y h := by
    obtain ⟨r,_,_,rfl⟩ := C.row k y h k (by omega)
    intro j
    simp only [add]
    omega
  combine h ys pos len all := by
    have group := fixedGroup C.ports C.eta C.offset C.A C.D C.modulus R.m R.positive R.div
      C.allowed R.word R.walk R.effect C.deposit
    apply atMultiple (fun k r => GroupRow.good (portsAt C.ports k) C.eta C.A r ∧ C.allowed k r)
      R.m R.toPayment.buffer R.M R.multiple R.high group h ys pos len
    intro y hy
    obtain ⟨k,hk,mem⟩ := all y hy
    exact C.row k y mem (h-1) (by omega)

structure Piece (G : Grammar Q d) where
  state : Q
  base : Vec d
  direction : Vec d
  data : Data G state base direction
  cert : Certificate data

def zone (T : Table D d q) (H : Nat) (boundary : Sets D d q) : Sets D d q :=
  fun p => Form.union [Height.roots T H p,boundary p] id

theorem zone_spec (T : Table D d q) (H : Nat) (boundary : Sets D d q) (p : Fin q) (x : Vec d) :
    (zone T H boundary p).atVec x ↔ Height.small (system T) H p x ∨ (boundary p).atVec x := by
  simp only [zone,Form.union_spec,List.mem_cons,List.not_mem_nil,or_false,or_and_right,
    exists_or,exists_eq_left,id_eq,Height.roots_spec]

structure Interior (T : Table D d q) where
  H : Nat
  boundary : Sets D d q
  valid : ∀ p x, (boundary p).atVec x → Reach (system T) p x
  pieces : List (Piece (grammar (system T) (fun p => (zone T H boundary p).atVec)))
  assign : ∀ h p x, AtMost (grammar (system T) (fun p => (zone T H boundary p).atVec)) h p x →
    ¬ Height.small (system T) H p x → ¬ (boundary p).atVec x →
    ∃ c ∈ pieces, c.state = p ∧ c.data.member h x

def split {T : Table D d q} (I : Interior T) : Split T where
  free := zone T I.H I.boundary
  extra := I.pieces.map fun c => ranked c.data c.cert
  sound p x h := by
    rcases (zone_spec ..).mp h with ⟨t,rt,vt,_⟩ | b
    · exact ⟨t,rt,vt⟩
    · exact I.valid p x b
  cover := by
    intro k p x t outside
    rw [zone_spec] at outside
    obtain ⟨c,hc,h,mem⟩ := I.assign k p x t (fun z => outside (.inl z)) (fun z => outside (.inr z))
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,h,mem⟩

abbrev Build (D : Nat) :=
  ∀ {d q}, d+1 ≤ D → (T : Table D (d+1) q) → (p : Fin q) →
    Binary (system T) → Component.Connected T p → Nonempty (Fork (system T) (q-1) p) →
    Cofinal (system T) p → Interior T

def core (build : Build D) : Component.CoreSolver D :=
  fun le T p bin conn fork cof => split (build le T p bin conn fork cof)

end AckermannBVASS.Batch
