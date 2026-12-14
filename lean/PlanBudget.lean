import StatePlan
namespace AckermannBVASS.Inventory
open Joint.Effective.Geometric LinearBVASS Small Eliminate

def baseFactor (s : Nat) := 2^s * (2*((s+(s+s))*(s*s+s*s+1))+1)^(2^s)
def baseWeight (s : Nat) := (2*((s+1)*(s+s)+(s+1)*(s+s))+1)^(2^s)+1
def adjustment (s : Nat) := baseFactor s * (s*(s+s))
def coefficients (s : Nat) := adjustment s + (adjustment s+1)*baseWeight s + baseWeight s
def preparePlan (s : Nat) := s + adjustment s + baseWeight s + coefficients s +
  requestTotal s s s s (coefficients s)

theorem prepare_elem : Elementary id preparePlan := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id baseFactor := by unfold baseFactor; elem_nat
  have b : Elementary id baseWeight := by unfold baseWeight; elem_nat
  have c : Elementary id adjustment := by unfold adjustment; elem_nat
  have v : Elementary id coefficients := by unfold coefficients; elem_nat
  unfold preparePlan requestTotal; elem_nat

theorem power_expand {x y : Nat} (h : x ≤ y) (l : d ≤ s) (p : 0 < y) :
    x^(2^d-1) ≤ y^(2^s) :=
  Nat.le_trans (Nat.pow_le_pow_left h _) (Nat.pow_le_pow_right p
    (Nat.le_trans (Nat.sub_le ..) (Nat.pow_le_pow_right (by decide) l)))

theorem prep_bounds {H : Fin m → Effect d} {w : Effect d} (e : D ≤ s) (l : d ≤ s) (t : m ≤ s)
    (h : ∀ i j, (H i j).natAbs ≤ s) (v : ∀ j, (w j).natAbs ≤ s) :
    let R := preparePlan s
    let M := coeffCost H s (weightLimit H w)
    s ≤ R ∧ adjust H s ≤ R ∧ weightLimit H w ≤ R ∧ M ≤ R ∧ requestTotal D d m s M ≤ R := by
  have a : factor H ≤ baseFactor s := by
    apply Nat.le_trans (factor_bound h)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) l)
    apply power_expand _ l (Nat.succ_pos _)
    width_mono
  have b : weightLimit H w ≤ baseWeight s := by
    apply Nat.le_trans (weights_bound h v)
    apply Nat.succ_le_succ
    apply power_expand _ l (Nat.succ_pos _)
    width_mono
  have c : adjust H s ≤ adjustment s := Nat.mul_le_mul a (Nat.mul_le_mul_right _ l)
  have g : coeffCost H s (weightLimit H w) ≤ coefficients s :=
    Nat.add_le_add (Nat.add_le_add c (Nat.mul_le_mul (Nat.succ_le_succ c) b)) b
  have f : requestTotal D d m s (coeffCost H s (weightLimit H w)) ≤
      requestTotal s s s s (coefficients s) := by
    unfold requestTotal
    apply Nat.add_le_add _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ g))
    width_mono
  unfold preparePlan; dsimp only; omega

def afterPlan (s : Nat) := (s+1+s)*s+rayCost s s s

theorem after_elem : Elementary id afterPlan := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold afterPlan rayCost; elem_nat

theorem bank_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d m q} {H : Fin m → Effect d} {w : Effect d}
      {E : Fin q → Fin q → Effect d → Prop} {p : Fin q},
      D ≤ s → d ≤ s → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) → (∀ j, (w j).natAbs ≤ s) →
      TourPlan D E p H s → (∀ u, EffectWalk E p p u → IntegerEffectSpan H (wordEffect u)) →
      Strict H w → ∃ b : CycleBank E p H w,
        b.period ≤ budget (max 2 D) k s ∧ ∀ i, volume (b.body i) ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := prepare_elem
  obtain ⟨j,g⟩ := shared_bank h
  obtain ⟨k,b⟩ := after_elem
  refine ⟨i+j+k,?_⟩
  intro s d m q H w E p e l t z u plan span dir
  obtain ⟨a,ap,al,v,pos,eq,vl⟩ := small_weights dir
  obtain ⟨B,mass,vol⟩ := g plan z span ap pos vl eq
  obtain ⟨x,y,r,c,mm⟩ := prep_bounds e l t z u
  let R := budget (max 2 D) (i+j) s
  have le : preparePlan s ≤ budget (max 2 D) i s :=
    Nat.le_trans (f s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have v₁ : preparePlan s ≤ R := Nat.le_trans le
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have v₂ : budget (max 2 D) j (requestTotal D d m s (coeffCost H s (weightLimit H w))) ≤ R := by
    unfold R budget; rw [iterate_add]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (Nat.le_trans mm le)
  have v₃ : afterPlan R ≤ budget (max 2 D) (i+j+k) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (b R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨B,Nat.le_trans mass (Nat.le_trans ?_ v₃),fun i => Nat.le_trans (vol i) (Nat.le_trans ?_ v₃)⟩
  · apply Nat.le_trans _ (Nat.le_add_right ..)
    exact Nat.mul_le_mul (Nat.add_le_add (Nat.succ_le_succ (Nat.le_trans y v₁)) v₂)
      (Nat.le_trans al (Nat.le_trans r v₁))
  apply Nat.le_trans _ (Nat.le_add_left ..)
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_trans x v₁) (Nat.succ_le_succ (Nat.le_trans c v₁)))
    (Nat.succ_le_succ v₂)
end AckermannBVASS.Inventory
