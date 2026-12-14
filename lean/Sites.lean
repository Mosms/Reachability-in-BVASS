import Activity

namespace AckermannBVASS.Batch
open Rank

variable {S : System Q d} {Z : Q → Vec d → Prop} {p u v r : Q}
    {X : Vec d → Prop} {C : CombinationColour X} {a : Effect d}

def unarySite (C : CombinationColour X) (used : (Transition.mk [u] a r,X) ∈ S.rules)
    (enter : EffectWalk (edge (grammar S Z) 0) p u w)
    (leave : EffectWalk (edge (grammar S Z) 0) r p l) :
    Occurrence (grammar S Z) p C where
  src := u
  dst := r
  fixed := a
  before := w
  after := l
  enter := enter
  leave := leave
  vary y hy _ := .inl ⟨a,X,y,used,hy,rfl⟩

def pairSite (C : CombinationColour X)
    (used : (Transition.mk [u,v] a r,X) ∈ S.rules ∨ (Transition.mk [v,u] a r,X) ∈ S.rules)
    (side : AtMost (grammar S Z) 0 v z)
    (enter : EffectWalk (edge (grammar S Z) 0) p u w)
    (leave : EffectWalk (edge (grammar S Z) 0) r p l) :
    Occurrence (grammar S Z) p C where
  src := u
  dst := r
  fixed := addEffect a (intVec z)
  before := w
  after := l
  enter := enter
  leave := leave
  vary y hy _ := by
    refine .inr ⟨v,addEffect a (intVec y),z,?_,side,?_⟩
    · rcases used with t | t
      · exact .inl ⟨a,X,y,t,hy,rfl⟩
      · exact .inr ⟨a,X,y,t,hy,rfl⟩
    · funext j
      simp only [addEffect]
      omega

def sideSite (C : CombinationColour X)
    (leaf : (Transition.mk [] (fun _ => 0) v,X) ∈ S.rules)
    (slot : rule S [u,v] r a ∨ rule S [v,u] r a)
    (enter : EffectWalk (edge (grammar S Z) 0) p u w)
    (leave : EffectWalk (edge (grammar S Z) 0) r p l) :
    Occurrence (grammar S Z) p C where
  src := u
  dst := r
  fixed := a
  before := w
  after := l
  enter := enter
  leave := leave
  vary y hy _ := .inr ⟨v,a,y,slot,.start (.inr
    ⟨_,⟨_,X,y,leaf,hy,rfl⟩,fun j => by simp [addEffect,intVec]⟩),rfl⟩

structure Site (G : Grammar Q d) (p : Q) where
  accepts : Vec d → Prop
  colour : CombinationColour accepts
  occurrence : Occurrence G p colour

variable {G : Grammar Q d} {b s : Vec d}

def collect (L : List (Site G p)) := Deposit.all G p (L.map fun t => t.occurrence.deposit)

structure Record (G : Grammar Q d) (p : Q) (b s : Vec d) where
  base : AtMost G 0 p b
  ports : List (PortVisit (edge G 0) p)
  sites : List (Site G p)
  eta : Effect d
  A : Nat
  count : Nat
  H : Fin count → Effect d
  lat : IntegerEffectSpan H (collect sites).offset
  links : IntegerEffectSpan H (wordEffect (PortVisit.connectorWord ports))

def Record.represents (R : Record G p b s) (h : Nat) (y : Vec d) :=
  ∀ k, h ≤ k+1 → ∃ r, (GroupRow.good (portsAt R.ports k) R.eta R.A r ∧
    (collect R.sites).member r.excess) ∧ Good b s y r

def Record.data (R : Record G p b s) : Data G p b s where
  base := R.base
  ports := R.ports
  eta := R.eta
  offset := (collect R.sites).offset
  A := R.A
  D := (collect R.sites).buffer
  modulus := (collect R.sites).m
  pos := (collect R.sites).pos
  count := R.count
  H := R.H
  lat := R.lat
  links := R.links
  allowed _ r := (collect R.sites).member r.excess
  deposit h rs pos div all :=
    (collect R.sites).forRows h rs pos div (fun r hr => (all r hr).2)
  member := R.represents
  row _ _ mem := mem

theorem Record.colour (R : Record G p b s)
    (anchor : Anchor G p b s) (tail : TailEffect (edge G 0) p R.H R.eta) :
    ∃ c : Ranked G, c.state = p ∧ c.base = b ∧ c.witness = R.represents :=
  Batch.colour R.data anchor tail

end AckermannBVASS.Batch
