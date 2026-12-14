import ThresholdCost
import InteriorHeight

namespace AckermannBVASS.Inventory
open Rows Siblings Tail Small LinearBVASS Joint.Effective.Geometric

def translateSize (s : Nat) := s*(s+s*(adjustment s*s))

theorem translate_elem : Elementary id translateSize := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold translateSize adjustment baseFactor; elem_nat

theorem coset_size {sel : Fin n → Fin d} {T : Table D d q} {H : Fin m → Effect d}
    {a : Fin q → Effect d} {z : Vec n} (ok : Cosets.charges T H a)
    (hit : Cosets.eligible sel H a p z = true) (l : d ≤ s) (r : n ≤ s) (t : m ≤ s)
    (h : ∀ i j, (H i j).natAbs ≤ s) (b : ∀ j, (a p j).natAbs ≤ s) (u : norm z ≤ s) :
    ∃ v, coset T p H v ∧ Tail.mask sel v = intVec z ∧ edgeMagnitude v ≤ translateSize s := by
  obtain ⟨_,⟨c,rfl⟩,eq⟩ := (Cosets.check_spec ..).mp hit
  let G := fun i => Tail.mask sel (H i)
  have hb (i j) : (G i j).natAbs ≤ s := h i (sel j)
  have f : factor G ≤ baseFactor s := by
    apply Nat.le_trans (factor_bound hb)
    apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) r)
    apply power_expand _ r (Nat.succ_pos _)
    width_mono
  have ge : edgeMagnitude (weightedEffect G c) ≤ s*(s+s) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ r)
    apply edge_upper
    intro j
    have v : a p (sel j) + weightedEffect G c j = (z j : Int) := congrFun eq j
    have := b (sel j)
    have := Nat.le_trans (norm_covers z j) u
    omega
  obtain ⟨x,e,g⟩ := short_coeff (H := G) (w := weightedEffect G c) ⟨c,rfl⟩
  have size (i) : (x i).natAbs ≤ adjustment s := Nat.le_trans (g i) (Nat.mul_le_mul f ge)
  refine ⟨addEffect (a p) (weightedEffect H x),?_,?_,?_⟩
  · intro y hy
    have q : addEffect (addEffect (a p) (weightedEffect H x)) (negEffect (intVec y)) =
        addEffect (weightedEffect H x) (negEffect (addEffect (intVec y) (negEffect (a p)))) := by
      funext j; simp only [addEffect,negEffect]; omega
    rw [q]
    exact IntegerEffectSpan.add ⟨x,rfl⟩ (ok p y hy).neg
  · funext j
    change a p (sel j) + weightedEffect G x j = _
    rw [e]; exact congrFun eq j
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ l)
  apply edge_upper
  intro j
  exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (b j)
    (Nat.le_trans (weighted_abs h size j) (Nat.mul_le_mul_right _ t)))

theorem cofinal_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {p}, TableSize s T → Cofinal (system T) p →
      ∀ B ≤ s, let R := budget (max 2 D) k s
      ∃ y, Height.small (system T) R p y ∧ norm y ≤ R ∧ ∀ j, B ≤ y j := by
  obtain ⟨i,f⟩ := cover_cost h
  obtain ⟨j,b⟩ := max_height
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,g⟩ := x.plus x
  refine ⟨i+j+k,?_⟩
  intro s d q T p a cof B l
  let z : Vec d := fun _ => B
  have v := Joint.norm_upper z (fun _ => l)
  obtain ⟨u,t,e⟩ := cof z
  have cover := (Height.cover_spec (Family.solver paths) T p z).mpr ⟨u,t,e⟩
  rw [Height.cover,Height.witness_spec] at cover
  obtain ⟨v',m⟩ := cover
  obtain ⟨c,u,_⟩ := (Family.formula paths _).covers v' m
  have w := ((f a p z v).2 c u).2.1
  have mc := c.base_mem
  simp only [Height.above,Relations.Form.post_spec,Relations.Form.action_spec,point_spec,
    exists_eq_left] at mc
  obtain ⟨y,r,eq⟩ := mc
  let R := budget (max 2 D) (i+j) s
  have r₁ : norm c.base ≤ R := Nat.le_trans w
    (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
  have r₂ : s ≤ R := LinearBVASS.grow ..
  have r₃ : R+R ≤ budget (max 2 D) (i+j+k) s := by
    unfold budget; rw [iterate_add]
    exact Nat.le_trans (g R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  refine ⟨y,small_up ((Height.roots_spec ..).mp r) ?_,Joint.norm_upper _ ?_,?_⟩
  · exact Nat.le_trans (Nat.le_trans (bound_size a z v) (b s))
      (mono (Nat.le_max_left ..) (by omega) (Nat.le_refl _))
  · intro j
    have := eq j
    have := Nat.le_trans (norm_covers c.base j) r₁
    simp only [negEffect,intVec,zero,z] at *
    omega
  intro j
  have := eq j
  simp only [negEffect,intVec,zero,z] at this
  omega
end AckermannBVASS.Inventory
