import Locations
namespace AckermannBVASS.Executable
open Rank Rows Batch LabelWord
variable {T : Table D d q} {Z : Fin q → Vec d → Prop} (inc : LabelWord.Covers T k Z)
    {p : Fin q}
local notation "U" => grammar (system T) Z

include inc in
theorem changeTree (t : AtMost (G T k) h i x) : AtMost U h i x := by
  induction t with
  | start b => exact .start (Or.imp_left (inc _ _) b)
  | up _ ih => exact .up ih
  | one e _ eq ih => exact .one e ih eq
  | two e _ _ eq l r => exact .two e l r eq

include inc in
theorem changeEdge (e : edge (G T k) 0 i j a) : edge U 0 i j a := by
  rcases e with h | ⟨l,b,x,t,g,rfl⟩
  · exact .inl h
  exact .inr ⟨l,b,x,t,changeTree inc g,rfl⟩

include inc in
theorem changePath (t : EffectWalk (edge (G T k) 0) i j w) : EffectWalk (edge U 0) i j w := by
  induction t with
  | nil => exact .nil
  | cons e _ ih => exact .cons (changeEdge inc e) ih

def changeSite (inc : LabelWord.Covers T k Z) (t : Site (G T k) p) : Site U p :=
  let o := t.occurrence
  ⟨t.accepts,t.colour,⟨o.src,o.dst,o.fixed,o.before,o.after,
    changePath inc o.enter,changePath inc o.leave,
    fun y h d => changeEdge inc (o.vary y h d)⟩⟩

def changePort (inc : LabelWord.Covers T k Z) (t : PortVisit (edge (G T k) 0) p) :
    PortVisit (edge U 0) p :=
  ⟨t.state,t.there,t.back,changePath inc t.outbound,changePath inc t.inbound⟩

theorem changeMatches {cs : List (Site (G T k) p)} (h : Matches cs L w) :
    Matches (cs.map (changeSite inc)) L w := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons e ih

theorem links (ps : List (PortVisit (edge (G T k) 0) p)) :
    PortVisit.connectorWord (ps.map (changePort inc)) = PortVisit.connectorWord ps := by
  induction ps with
  | nil => rfl
  | cons a ps ih =>
    unfold PortVisit.connectorWord at *
    simp only [List.map_cons,List.flatMap_cons,ih]
    rfl

theorem preserve (cs : List (Site (G T k) p)) :
    let a := Batch.collect (cs.map (changeSite inc))
    let b := Batch.collect cs
    a.offset = b.offset ∧ a.m = b.m ∧ a.buffer = b.buffer := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨o,m,b⟩ := ih
    simp only [Batch.collect,Deposit.all,List.map_cons,List.foldr_cons,Deposit.join] at o m b ⊢
    rw [o,m,b]
    exact ⟨rfl,rfl,rfl⟩

theorem real (T : Table D d q) (k : Nat) :
    ∀ i x, Height.small (system T) k i x → Reach (system T) i x :=
  fun _ _ h => by obtain ⟨t,r,v,_⟩ := h; exact ⟨t,r,v⟩
end AckermannBVASS.Executable
