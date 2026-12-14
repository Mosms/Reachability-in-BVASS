import TourPlan

namespace AckermannBVASS.Inventory
open Relations Joint.Effective.Geometric

theorem mono_bound {P : List (Vec d)} (l : P.length ≤ s) (h : ∀ v ∈ P, norm v ≤ s)
    (u : Vec P.length) (g : ∀ i, u i ≤ M) (j : Fin d) :
    monoidSum P u j ≤ s*s*M := by
  have bound (L : List (Vec d)) (w : Vec L.length) (g : ∀ i, w i ≤ M)
        (t : ∀ v ∈ L, norm v ≤ s) : monoidSum L w j ≤ L.length*s*M := by
      unfold monoidSum
      let f := fun i : Fin L.length => w i * L.get i j
      have z := Joint.PlaneRank.sum_map (List.ofFn f) id (n := s*M) (by
        intro v m
        obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
        change w i * L.get i j ≤ s*M
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul (Nat.le_trans (norm_covers _ j) (t _ (List.get_mem ..))) (g _))
      simpa [f,Nat.mul_assoc] using z
  exact Nat.le_trans (bound _ u g h) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ l))

def labelCost (s : Nat) := s+s*s
def periodCost (s : Nat) := s+(1+s*(s+labelCost s)+s)

theorem label_bound {P : List (Vec d)} (l : P.length ≤ s) (h : ∀ v ∈ P, norm v ≤ s)
    (u : Vec P.length) (g : ∀ i, u i ≤ M) (j : Fin d) :
    s + monoidSum P u j ≤ labelCost s*(M+1) := by
  have := mono_bound l h u g j
  unfold labelCost
  rw [Nat.add_mul,Nat.mul_succ,Nat.mul_succ]
  omega

theorem cost_high (a M k : Nat) : a ≤ rayCost a M k :=
  Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos M))
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos k))

theorem period_volume {u v : List (Effect d)} (a : Effect d) (y : Vec d)
    (l : volume u ≤ s) (r : volume v ≤ s) (dim : d ≤ s) (le : ∀ j, (a j).natAbs ≤ s)
    (h : ∀ j, y j ≤ rayCost (labelCost s) M k) :
    volume (u++(addEffect a (intVec y))::v) ≤ rayCost (periodCost s) M k := by
  have e : edgeMagnitude (addEffect a (intVec y)) ≤ rayCost (s*(s+labelCost s)) M k := by
    rw [rayCost,Nat.mul_assoc,Nat.mul_assoc s]
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ dim)
    apply edge_upper
    intro j
    apply Nat.le_trans (Int.natAbs_add_le ..)
    rw [Nat.add_mul s (labelCost s),← Nat.mul_assoc,← Nat.mul_assoc (labelCost s)]
    exact Nat.add_le_add (Nat.le_trans (le _) (cost_high ..)) (by simpa [intVec,rayCost] using h j)
  have a₁ := cost_high 1 M k
  have a₂ := cost_high s M k
  have c : volume (addEffect a (intVec y)::v) =
      1+edgeMagnitude (addEffect a (intVec y))+volume v := by
    simp [volume,wordMagnitude]; omega
  rw [volume_append,c]
  unfold periodCost
  simp only [rayCost,Nat.add_mul] at e a₁ a₂ ⊢
  omega

theorem period_plan {E : Fin q → Fin q → Effect d → Prop}
    {F : Form D d} (c : TailColour F.atVec) {a : Effect d}
    (step : ∀ x, F.atVec x → E p r (addEffect a (intVec x)))
    (left : EffectWalk E o p u) (right : EffectWalk E r o v)
    (l : volume u ≤ s) (g : volume v ≤ s) (dim : d ≤ s)
    (le : ∀ j, (a j).natAbs ≤ s) (f : Width s F) (h : Fields s c) :
    TourPlan D E o (vectors c.periods) (periodCost s) := by
  have base (j) := Nat.le_trans (norm_covers c.base j) h.2.1
  have l₁ : s ≤ labelCost s := Nat.le_add_right ..
  have l₂ : labelCost s ≤ periodCost s := by
    have h₁ := Nat.mul_le_mul_left s (show s ≤ s+labelCost s from Nat.le_add_right ..)
    unfold periodCost labelCost at *; omega
  refine ⟨_,left.append (.cons (step c.base c.base_mem) right),?_,?_⟩
  · simpa [rayCost] using period_volume (M := 0) (k := 0) a c.base l g dim le
      (fun j => Nat.le_trans (base j) (Nat.le_trans l₁ (cost_high ..)))
  intro M x y pos hx hy
  let z := add c.base (monoidSum c.periods x)
  let w := monoidSum c.periods y
  let R : Request D d := ⟨F,intVec z,intVec w⟩
  have v₁ (j) : z j ≤ labelCost s*(M+1) :=
    Nat.le_trans (Nat.add_le_add_right (base j) _)
      (label_bound h.2.2.1 h.2.2.2 x hx j)
  have v₂ (j) : w j ≤ labelCost s*(M+1) :=
    Nat.le_trans (Nat.le_add_left ..) (label_bound h.2.2.1 h.2.2.2 y hy j)
  obtain ⟨N,t⟩ := c.tail z w ⟨x,rfl⟩ ⟨y,pos,rfl⟩
  refine ⟨[R],by simp [periodCost]; omega,?_,⟨N,?_⟩,?_⟩
  · intro i m
    obtain rfl := List.mem_singleton.mp m
    have bound := Nat.mul_le_mul_right (M+1) l₂
    exact ⟨f.up (Nat.le_trans (Nat.le_trans l₁ l₂) (Nat.le_mul_of_pos_right _ (by omega))),
      fun j => by simpa [R,intVec] using Nat.le_trans (v₁ j) bound,
      fun j => by simpa [R,intVec] using Nat.le_trans (v₂ j) bound⟩
  · intro k lk i m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨_,t k lk,fun j => by simp [R,add,nsmul,intVec,Int.mul_comm]⟩
  intro k hit
  obtain ⟨e,mem,eq⟩ := hit R List.mem_cons_self
  refine ⟨_,left.append (.cons (step e mem) right),period_volume a e l g dim le ?_,?_⟩
  · intro j
    have ev : e j = z j + w j*k := by
      exact Int.ofNat_inj.mp (by simpa [R,intVec] using eq j)
    rw [ev,rayCost,Nat.mul_succ,Nat.add_comm _ (labelCost s*(M+1))]
    exact Nat.add_le_add (v₁ j) (Nat.mul_le_mul_right _ (v₂ j))
  rw [wordEffect_append,wordEffect_cons,wordEffect_append,wordEffect_cons,
    weightedEffect_add,weightedEffect_scale]
  have wx : weightedEffect (vectors c.periods) (fun i => (x i : Int)) = intVec (monoidSum c.periods x) := weighted ..
  have wy : weightedEffect (vectors c.periods) (fun i => (y i : Int)) = intVec (monoidSum c.periods y) := weighted ..
  rw [wx,wy]
  funext j
  have ev := eq j
  simp only [R,z,w,intVec,add,addEffect,Int.natCast_add] at ev ⊢
  rw [Int.mul_comm _ (k : Int)] at ev
  omega
end AckermannBVASS.Inventory
