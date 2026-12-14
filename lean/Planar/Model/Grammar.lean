import Std

namespace Planar

abbrev Point := Nat × Nat
abbrev Update := Int × Int
abbrev Config := Nat × Point

structure System where
  states : Nat
  facts : List Config
  unary : List (Nat × Update × Nat)
  fork : List (Nat × Nat × Update × Nat)
  deriving DecidableEq

def System.LossBound (g : System) (M : Nat) : Prop :=
  (∀ p a q, (p,a,q) ∈ g.unary → -(M:Int) ≤ a.1 ∧ -(M:Int) ≤ a.2) ∧
  (∀ p r a q, (p,r,a,q) ∈ g.fork → -(M:Int) ≤ a.1 ∧ -(M:Int) ≤ a.2)

def Point.shift (v : Point) (a : Update) : Option Point :=
  let x := (v.1 : Int) + a.1
  let y := (v.2 : Int) + a.2
  if 0 ≤ x ∧ 0 ≤ y then some (x.toNat, y.toNat) else none

def Point.plus (v w : Point) : Point := (v.1+w.1, v.2+w.2)

theorem Point.shift_iff {u v : Point} {a : Update} :
    u.shift a = some v ↔ (v.1 : Int) = u.1 + a.1 ∧ (v.2 : Int) = u.2 + a.2 := by
  cases v with
  | mk x y =>
    simp only [shift]
    split <;> simp_all <;> omega

inductive Proof (g : System) (allowed : Config → Prop) : Config → Prop where
  | fact : t ∈ g.facts → t.1 < g.states → allowed t → Proof g allowed t
  | unary : Proof g allowed (p,u) → (p,a,q) ∈ g.unary → u.shift a = some v →
      q < g.states → allowed (q,v) → Proof g allowed (q,v)
  | fork : Proof g allowed (p,u) → Proof g allowed (r,w) → (p,r,a,q) ∈ g.fork →
      (u.plus w).shift a = some v → q < g.states → allowed (q,v) → Proof g allowed (q,v)

abbrev Reach (g : System) := Proof g (fun _ => True)

theorem Proof.mono (imp : ∀ t, A t → B t) (h : Proof g A t) : Proof g B t := by
  induction h with
  | fact mem st ok => exact .fact mem st (imp _ ok)
  | unary _ mem eq st ok ih => exact .unary ih mem eq st (imp _ ok)
  | fork _ _ mem eq st ok il ir => exact .fork il ir mem eq st (imp _ ok)

def inBox (U : Nat) (t : Config) : Prop := t.2.1 ≤ U ∧ t.2.2 ≤ U

theorem finite_witness (h : Reach g t) : ∃ U, Proof g (inBox U) t := by
  have up {k m : Nat} (le : k ≤ m) := fun (v : Config) (hv : inBox k v) =>
    (show inBox m v from ⟨Nat.le_trans hv.1 le,Nat.le_trans hv.2 le⟩)
  induction h with
  | fact mem st _ => exact ⟨_, .fact mem st ⟨Nat.le_max_left .., Nat.le_max_right ..⟩⟩
  | @unary p u a q v _ mem eq st _ ih =>
    obtain ⟨k,hh⟩ := ih
    let m := max k (max v.1 v.2)
    exact ⟨m,.unary (hh.mono (up (Nat.le_max_left ..))) mem eq st
      ⟨Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..),Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)⟩⟩
  | @fork p u r w a q v _ _ mem eq st _ il ir =>
    obtain ⟨i,hi⟩ := il; obtain ⟨j,hj⟩ := ir
    let m := max (max i j) (max v.1 v.2)
    exact ⟨m,.fork (hi.mono (up (by dsimp [m]; omega))) (hj.mono (up (by dsimp [m]; omega))) mem eq st
      ⟨by dsimp [m]; omega,by dsimp [m]; omega⟩⟩

end Planar
