import LinearTail
namespace AckermannBVASS.Joint
open UnaryPrune PlaneRank

theorem need_le (b : Vec d) (w : List (Effect d)) (i : Fin d) :
    need b w i ≤ b i + wordMagnitude w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    have := edge_abs_le a i
    change ((need b w i : Int)-a i).toNat ≤ b i + (edgeMagnitude a + wordMagnitude w)
    omega

def reachSize (V : OrdinaryVASS d) (B : Nat) :=
  bound V (fun _ => B + V.states * W V) + V.states

def reachCost (V : OrdinaryVASS d) (B : Nat) := B + reachSize V B * W V

variable {V : OrdinaryVASS d} {L : LinearChart n} {p : Fin V.states} {i : Fin d → Fin n}

theorem short_high (conn : Strong V) (all : Unbounded V p i L) (o : Fin V.states) (B : Nat) :
    ∃ x, L.holds x ∧ ∃ w : List (Effect d), w.length ≤ reachSize V B ∧
      EffectWalk V.edge p o w ∧ dominates (project i x) (need (fun _ => B) w) := by
  let b : Vec d := fun _ => B + V.states * W V
  obtain ⟨x,hx,h⟩ := all b
  obtain ⟨q,y,u,l,g,t,hi⟩ := short V b h
  obtain ⟨v,m,r⟩ := route V q o conn
  have pay := Nat.le_trans (mass_le r) (Nat.mul_le_mul_right _ m)
  obtain ⟨z,f⟩ := Residue.large (u := v) (x := y) (fun j => Nat.le_trans pay
    (Nat.le_trans (Nat.le_add_left ..) (hi j)))
  refine ⟨x,hx,u++v,by rw [List.length_append]; exact Nat.add_le_add l m,g.append r,
    (need_spec ..).mpr ⟨z,t.append f,?_⟩⟩
  intro j
  have a := congrFun f.output j
  have e : B + V.states * W V ≤ y j := hi j
  have := wordEffect_abs_le v j
  simp only [intVec,addEffect] at a
  dsimp; omega

theorem short_access (conn : Strong V) (all : Unbounded V p i L) (o : Fin V.states) (B : Nat) :
    ∃ w : List (Effect d), w.length ≤ reachSize V B ∧ EffectWalk V.edge p o w ∧
      ∀ k ≥ reachCost V B, ∃ y, Trace (intVec (project i (along L k))) w (intVec y) ∧
        ∀ j, B ≤ y j := by
  obtain ⟨x,hx,w,l,g,h⟩ := short_high conn all o B
  refine ⟨w,l,g,fun k le => (need_spec (fun _ => B) w _).mp ?_⟩
  intro j
  change need _ w j ≤ L.1 (i j) + k * periodSum L.2 (i j)
  by_cases z : periodSum L.2 (i j) = 0
  · obtain ⟨r,hr⟩ := reaches (Dimension.basePoint L) hx
      (show PositiveDirection L.2 (periodSum L.2) from ⟨fun _ => 1,fun _ => Nat.zero_lt_one,rfl⟩)
    have t := hr r (Nat.le_refl _) (i j)
    simp only [add,nsmul,z,Nat.mul_zero] at t ⊢
    exact Nat.le_trans (h j) t
  · have pay := Nat.le_trans (mass_le g) (Nat.mul_le_mul_right _ l)
    have a := Nat.le_trans (need_le (fun _ : Fin d => B) w j) (Nat.add_le_add_left pay B)
    have := Nat.mul_le_mul_left k (show 1 ≤ periodSum L.2 (i j) by omega)
    unfold reachCost at le
    omega
end AckermannBVASS.Joint
