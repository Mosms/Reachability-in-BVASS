import Std

namespace Planar.Paths.Rays

abbrev Vec := Int × Int

def det (u v : Vec) : Int := u.1*v.2 - u.2*v.1
def combine (s t : Int) (u v : Vec) : Vec :=
  (s*u.1+t*v.1, s*u.2+t*v.2)
def scale (s : Int) (u : Vec) : Vec := (s*u.1,s*u.2)
def plus (u v : Vec) : Vec := (u.1+v.1,u.2+v.2)

theorem cramer (u v b : Vec) : scale (det u v) b =
    combine (det b v) (det u b) u v := by
  apply Prod.ext <;> simp [scale, combine, det] <;> grind

theorem circuit (u v w : Vec) : plus (combine (det v w) (det w u) u v)
    (scale (det u v) w) = (0,0) := by
  apply Prod.ext <;> simp [plus, combine, scale, det] <;> grind

theorem det_bound {u v : Vec} {A B : Nat}
    (ux : u.1.natAbs ≤ A) (uy : u.2.natAbs ≤ A)
    (vx : v.1.natAbs ≤ B) (vy : v.2.natAbs ≤ B) :
    (det u v).natAbs ≤ 2*A*B := by
  have h := Int.natAbs_add_le (u.1*v.2) (-(u.2*v.1))
  simp only [Int.natAbs_neg, Int.natAbs_mul] at h
  have h₁ := Nat.mul_le_mul ux vy
  have h₂ := Nat.mul_le_mul uy vx
  simp only [det, Int.sub_eq_add_neg]
  rw [Nat.mul_assoc]
  omega

theorem positive_cramer (u v b : Vec) :
    ∃ a c : Int, scale ((det u v).natAbs : Int) b = combine a c u v ∧
      a.natAbs = (det b v).natAbs ∧ c.natAbs = (det u b).natAbs := by
  have eq := cramer u v b
  by_cases sg : 0 ≤ det u v
  · rw [← Int.eq_natAbs_of_nonneg sg]
    exact ⟨_, _, eq, rfl, rfl⟩
  · have neg : det u v = -((det u v).natAbs : Int) := Int.eq_neg_natAbs_of_nonpos (by omega)
    refine ⟨-(det b v), -(det u b), ?_, by simp, by simp⟩
    have eq' := congrArg (scale (-1)) eq
    rw [neg] at eq'
    apply Prod.ext
    · have h := congrArg Prod.fst eq'
      simp only [scale, combine] at h ⊢
      grind
    · have h := congrArg Prod.snd eq'
      simp only [scale, combine] at h ⊢
      grind

/-- The two extra cycle multiplicities are natural numbers. Their addition to
the determinant-many copies of the baseline realizes the scaled ray exactly. -/
theorem mixed_ray_bounded (u v b : Vec) (a c : Int) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ∃ H n₁ n₂ : Nat, 0 < H ∧
      H ≤ 1 + max (det b v).natAbs (det u b).natAbs ∧
      (n₁:Int) ≤ (H:Int)*a+H ∧ (n₂:Int) ≤ (H:Int)*c+H ∧
      plus (scale ((det u v).natAbs : Int) b) (combine n₁ n₂ u v) =
        scale H (combine a c u v) := by
  obtain ⟨s,t,h,hs,ht⟩ := positive_cramer u v b
  let H := 1 + max s.natAbs t.natAbs
  have Hpos : 0 < H := by dsimp [H]; omega
  have hs' : s ≤ (H : Int) := by
    have := Int.le_natAbs (a:=s)
    have := Nat.le_max_left s.natAbs t.natAbs
    dsimp [H]; omega
  have ht' : t ≤ (H : Int) := by
    have := Int.le_natAbs (a:=t)
    have := Nat.le_max_right s.natAbs t.natAbs
    dsimp [H]; omega
  have low (j : Int) (le : j.natAbs≤H) : -(H:Int)≤j := by
    have h := Int.le_natAbs (a:=-j); rw [Int.natAbs_neg] at h; omega
  have sl := low s (by dsimp [H]; have := Nat.le_max_left s.natAbs t.natAbs; omega)
  have tl := low t (by dsimp [H]; have := Nat.le_max_right s.natAbs t.natAbs; omega)
  have f {j p : Int} (hj : 1 ≤ j) (hp : p ≤ (H : Int)) : 0 ≤ (H : Int)*j-p := by
    have hmul := Int.mul_nonneg (show 0 ≤ (H : Int) by omega) (show 0 ≤ j-1 by omega)
    grind
  refine ⟨H, ((H:Int)*a-s).toNat, ((H:Int)*c-t).toNat,
    Hpos, by simp [H, hs, ht], by rw [Int.toNat_of_nonneg (f ha hs')]; omega,
    by rw [Int.toNat_of_nonneg (f hc ht')]; omega, ?_⟩
  rw [Int.toNat_of_nonneg (f ha hs'), Int.toNat_of_nonneg (f hc ht'), h]
  apply Prod.ext <;> simp [plus, scale, combine] <;> grind

theorem mixed_ray (u v b : Vec) (a c : Int) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    ∃ H n₁ n₂ : Nat, 0 < H ∧ H ≤ 1 + max (det b v).natAbs (det u b).natAbs ∧
      plus (scale ((det u v).natAbs : Int) b) (combine n₁ n₂ u v) =
        scale H (combine a c u v) := by
  obtain ⟨H,n,m,h,bound,_,_,eq⟩ := mixed_ray_bounded u v b a c ha hc
  exact ⟨H,n,m,h,bound,eq⟩

/-- An integer relation on at most three frequent vectors contradicts
lexicographic minimality. The nonzero coefficient at the first changed
coordinate is oriented positively before applying this fact. -/
theorem perturb_three {a b c n₁ n₂ n₃ : Int} {u v w : Vec}
    (relation : plus (combine a b u v) (scale c w) = (0,0))
    (ha : a ≤ n₁) (hb : b ≤ n₂) (hc : c ≤ n₃) (smaller : 0 < a) :
    0 ≤ n₁-a ∧ 0 ≤ n₂-b ∧ 0 ≤ n₃-c ∧ n₁-a < n₁ ∧
      plus (combine (n₁-a) (n₂-b) u v) (scale (n₃-c) w) =
        plus (combine n₁ n₂ u v) (scale n₃ w) := by
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  apply Prod.ext
  · have h := congrArg Prod.fst relation
    simp only [plus, scale, combine] at h ⊢
    grind
  · have h := congrArg Prod.snd relation
    simp only [plus, scale, combine] at h ⊢
    grind

end Planar.Paths.Rays
