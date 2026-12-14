import PlanOffset
namespace AckermannBVASS.Inventory
open LinearBVASS Small Joint.Effective.Geometric
variable {E : Fin q → Fin q → Effect d → Prop} {p : Fin q}
    {H : Fin m → Effect d} {w : Effect d}

def requestTotal (D d m s M : Nat) := d+D+(m+m+1)*s+s*(M+1)

theorem shared_bank {solve : Family.Paths D} (ok : PathLimit solve) :
    ∃ j, ∀ {d m q s A a} {E : Fin q → Fin q → Effect d → Prop} {p : Fin q}
      {H : Fin m → Effect d} {w : Effect d} {v : Vec m},
      TourPlan D E p H s → (∀ i r, (H i r).natAbs ≤ s) →
      (∀ u, EffectWalk E p p u → IntegerEffectSpan H (wordEffect u)) →
      0 < a → (∀ i, 0 < v i) → (∀ i, v i ≤ A) →
      weightedEffect H (intVec v) = scaleEffect a w →
      let M := coeffCost H s A
      let N := budget (max 2 D) j (requestTotal D d m s M)
      ∃ b : CycleBank E p H w, b.period ≤ (adjust H s+1+N)*a ∧
        ∀ i, volume (b.body i) ≤ rayCost s M N := by
  classical
  obtain ⟨j,small⟩ := common_time ok
  refine ⟨j,?_⟩
  intro d m q s A a E p H w v plan h span ap pos le dir M N
  obtain ⟨base,t,l,pay⟩ := plan
  let I := Fin (m+m+1)
  have each (i : I) :
      ∃ L : List (Request D d), L.length ≤ s ∧ (∀ r ∈ L, r.fits (s*(M+1))) ∧
        (∃ n, ∀ k ≥ n, ∀ r ∈ L, r.holds k) ∧
        ∀ k, (∀ r ∈ L, r.holds k) → ∃ u, EffectWalk E p p u ∧
          volume u ≤ rayCost s M k ∧ wordEffect u =
            addEffect (scaleEffect ((adjust H s+1+k)*a) w) (offsetKind H i) := by
    obtain ⟨u,b,e⟩ := corrected h l (span _ t) i pos le dir
    obtain ⟨L,count,fit,ev,y⟩ := pay M u v pos b (fun i => Nat.le_trans (le i) (Nat.le_add_left ..))
    refine ⟨L,count,fit,ev,?_⟩
    intro k hit
    obtain ⟨z,f,g,r⟩ := y k hit
    exact ⟨z,f,g,r.trans (e k)⟩
  let L := fun i => Classical.choose (each i)
  have spec (i) := Classical.choose_spec (each i)
  let S := (List.finRange (m+m+1)).flatMap L
  have len : S.length ≤ (m+m+1)*s := by
    simpa only [S,List.length_finRange] using Joint.PlaneRank.flat_bound (List.finRange (m+m+1)) L
      (n := s) (fun i => (spec i).1)
  have hit : ∃ k, ∀ r ∈ S, r.holds k := by
    obtain ⟨k,f⟩ := Tail.uniform (R := fun i k => ∀ r ∈ L i, r.holds k)
      (List.finRange (m+m+1)) (fun i => (spec i).2.2.1)
    refine ⟨k,?_⟩
    intro r m
    obtain ⟨i,t,u⟩ := List.mem_flatMap.mp m
    exact f k (Nat.le_refl _) _ t r u
  let B := requestTotal D d m s M
  have fit (r) (mem : r ∈ S) : r.fits B := by
    obtain ⟨i,_,z⟩ := List.mem_flatMap.mp mem
    exact request_up ((spec i).2.1 r z) (Nat.le_add_left ..)
  obtain ⟨k,hk,f⟩ := small (s := B) (by unfold B requestTotal; omega)
    (by unfold B requestTotal; omega) (by unfold B requestTotal; omega) fit hit
  have get (i) := (spec i).2.2.2 k (fun r e =>
    f r (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,e⟩))
  let body := fun i => Classical.choose (get i)
  have out (i) := Classical.choose_spec (get i)
  exact ⟨⟨(adjust H s+1+k)*a,Nat.mul_pos (by omega) ap,body,
    fun i => (out i).1,fun i => (out i).2.2⟩,
    Nat.mul_le_mul_right _ (Nat.add_le_add_left hk _),
    fun i => Nat.le_trans (out i).2.1 (Nat.mul_le_mul_left _ (Nat.succ_le_succ hk))⟩
end AckermannBVASS.Inventory
