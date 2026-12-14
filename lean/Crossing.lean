import InducedPath

namespace AckermannBVASS.Joint
open Relations Invariant

variable {V : OrdinaryVASS d} (C : Cut V)

theorem stays (path : Path V.graph p x q y) (m : p ∈ C.right) : Within V C.right p x q y := by
  induction path with
  | nil => exact within_nil _ _ m _
  | cons e _ ih =>
    obtain ⟨a,h,_⟩ := OrdinaryVASS.step_iff.mp e
    exact within_cons _ _ m e (ih (C.closed _ _ a h m))

def crossing (p : Fin V.states) (x : Vec d) (q : Fin V.states) (y : Vec d) :=
  ∃ i u j v, Within V C.left p x i u ∧ AckermannBVASS.step V.graph i j u v ∧
    Within V C.right j v q y

theorem cross (path : Path V.graph p x q y) (m : p ∈ C.left) :
    Within V C.left p x q y ∨ crossing C p x q y := by
  induction path with
  | nil => exact .inl (within_nil _ _ m _)
  | @cons p i x u q y e rest ih =>
    rcases C.cover i with l | r
    · rcases ih l with a | ⟨j,w,b,v,h,t,g⟩
      · exact .inl (within_cons _ _ m e a)
      exact .inr ⟨j,w,b,v,within_cons _ _ m e h,t,g⟩
    · exact .inr ⟨_,_,_,_,within_nil _ _ m _,e,stays C rest r⟩

theorem cut_spec (p q : Fin V.states) (x y : Vec d) :
    Path V.graph p x q y ↔ Within V C.left p x q y ∨ Within V C.right p x q y ∨
      crossing C p x q y := by
  constructor
  · intro path
    rcases C.cover p with l | r
    · exact (cross C path l).imp_right Or.inr
    · exact .inr (.inl (stays C path r))
  · rintro (l | r | ⟨i,u,j,v,h,e,k⟩)
    · exact within_back V _ l
    · exact within_back V _ r
    exact (within_back V _ h).trans (.cons e (within_back V _ k))

def transition (V : OrdinaryVASS d) (p q : Fin V.states) : Presburger (d+d) :=
  .not (.all ((V.edges.filter fun e => e.source == p && e.target == q).map fun e =>
    .not (zeros fun j => ((coord (j.castAdd d)).add (.const _ (e.update j))).add
      ((coord (j.natAdd d)).scale (-1)))))

theorem transition_spec (V : OrdinaryVASS d) (p q : Fin V.states) (x y : Vec d) :
    (transition V p q).holds (pack x y) ↔ AckermannBVASS.step V.graph p q x y := by
  rw [OrdinaryVASS.step_iff]
  simp only [transition,Presburger.holds,Presburger.all_correct,List.forall_mem_map,List.mem_filter,
    Bool.and_eq_true,beq_iff_eq,zeros_iff,AffineTerm.value_add,AffineTerm.value_scale,
    AffineTerm.value_const,coord_eval,pack_l,pack_r]
  constructor
  · intro h
    obtain ⟨⟨s,t,a⟩,k⟩ := Classical.not_forall.mp h
    apply Classical.byContradiction
    intro no
    apply k
    rintro ⟨mem,rfl,rfl⟩ eq
    apply no
    refine ⟨a,mem,fun j => ?_⟩
    have := eq j
    dsimp only at this
    simp [sumList,zero]
    omega
  · rintro ⟨a,mem,eq⟩ h
    apply h _ ⟨mem,rfl,rfl⟩
    intro j
    have := eq j
    simp [sumList,zero] at this
    dsimp only
    omega

end AckermannBVASS.Joint
