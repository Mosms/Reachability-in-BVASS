import PlannedSize
namespace AckermannBVASS.Inventory
open Joint.Effective.Geometric LinearBVASS Rows

theorem TourPlan.move {E : Fin q → Fin q → Effect d → Prop} {H : Fin m → Effect d}
    (a : TourPlan D E o H s) (l : EffectWalk E p o u) (r : EffectWalk E o p v)
    (g : volume u ≤ t) (h : volume v ≤ t) :
    TourPlan D E p H (t+(s+t)) := by
  obtain ⟨w,path,vol,body⟩ := a
  refine ⟨_,l.append (path.append r),by rw [volume_append,volume_append]; omega,?_⟩
  intro M x y pos b c
  obtain ⟨L,len,fit,ev,pay⟩ := body M x y pos b c
  refine ⟨L,by omega,fun i m => request_up (fit i m) (Nat.mul_le_mul_right _ (by omega)),ev,?_⟩
  intro k ok
  obtain ⟨z,e,f,m⟩ := pay k ok
  refine ⟨_,l.append (e.append r),?_,?_⟩
  · rw [volume_append,volume_append]
    have := cost_high t M k
    simp only [rayCost,Nat.add_mul] at this f ⊢
    omega
  simp only [wordEffect_append,m]
  funext i; simp only [addEffect]; omega

theorem state_plan {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q), TableSize s T →
      let R := budget (max 2 D) k s
      let A := data T paths g o
      TourPlan D (short T (height T)) p A.H R ∧ A.size ≤ R ∧
        (∀ i j, (A.H i j).natAbs ≤ R) ∧ height T ≤ R := by
  obtain ⟨i,f⟩ := inventory_tags h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id routeMax := by unfold routeMax graphWeight; elem_nat
  obtain ⟨j,b⟩ := (a.plus (plan_elem.plus a)).plus max_height
  refine ⟨i+j,?_⟩
  intro s d q T g o p v
  let B := budget (max 2 D) i s
  let R := budget (max 2 D) (i+j) s
  have l : s ≤ B := LinearBVASS.grow ..
  have lim : routeMax B + (planMax B + routeMax B) + maxHeight B ≤ R := by
    unfold R budget; rw [iterate_add]
    exact Nat.le_trans (b B) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  obtain ⟨n,u⟩ := f v
  have d₁ := Nat.le_trans v.dim l
  have q₁ := Nat.le_trans v.states l
  have z := plan_size g o d₁ q₁ n u
  have m : routeSize (baseGraph T paths) ≤ routeMax B :=
    Nat.add_le_add q₁ (Nat.mul_le_mul q₁ (graph_weight d₁ n u))
  obtain ⟨u₁,t₁,h₁⟩ := base_routes T paths p o g
  obtain ⟨u₂,t₂,h₂⟩ := base_routes T paths o p g
  have st : Planned (short T (height T)) (data T paths g o) (R-(routeMax B+routeMax B)) :=
    z.up (by omega)
  have mv := st.plan.move t₁ t₂ (Nat.le_trans h₁ m) (Nat.le_trans h₂ m)
  rw [show routeMax B+(R-(routeMax B+routeMax B)+routeMax B) = R by omega] at mv
  have vl : planMax B ≤ R := by omega
  exact ⟨mv,Nat.le_trans z.size vl,fun i j => Nat.le_trans (z.abs i j) vl,
    Nat.le_trans (bound_size (v.up l) (zero d) (Joint.norm_upper _ (fun _ => Nat.zero_le _)))
      (Nat.le_trans (Nat.le_add_left ..) lim)⟩
end AckermannBVASS.Inventory
