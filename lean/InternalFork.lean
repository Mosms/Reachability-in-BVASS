import WaveScale
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


theorem tail_walk (e : Tail.edge T p r a) : ∃ u, SpineEdge (system T) p r u := by
  rcases e with single | ⟨s,b,y,pair,run,_⟩
  · obtain ⟨a,X,v,m,h,_⟩ := single
    exact ⟨_,_,X,v,[],[],m,h,rfl,rfl,by simp,rfl⟩
  obtain ⟨t,rt,ok⟩ := Rank.sound (fun _ _ h => h) run
  rcases pair with l | u
  · obtain ⟨a,X,v,m,h,_⟩ := l
    exact ⟨_,_,X,v,[],[t],m,h,rfl,by simp [rt],by simpa using ok,rfl⟩
  obtain ⟨a,X,v,m,h,_⟩ := u
  exact ⟨_,_,X,v,[t],[],m,h,rfl,by simp [rt],by simpa using ok,rfl⟩

theorem comes.walk (e : comes T p r) : Walk (system T) (q-1) p r := by
  obtain ⟨u,g⟩ := e
  induction g with
  | nil => exact .nil
  | cons e _ ih =>
    obtain ⟨_,h⟩ := tail_walk e
    exact Walk.short (.cons h ih)

theorem internal_cofinal (solve : Unary.Solver D d) (inside : Internal T p)
    (large : Reindex.large solve T p = true) : Cofinal (system T) p := by
  obtain ⟨s,r,a,pair,l,m,y,h⟩ := inside
  have u : comes T p r := ⟨_,.cons (.inr ⟨_,_,_,pair,.start (.inl h),rfl⟩) .nil⟩
  have w := (u.trans m).walk
  have fork : Nonempty (Fork (system T) (q-1) p) := by
    rcases pair with e | e
    · obtain ⟨a,X,v,m,h,_⟩ := e
      exact ⟨⟨p,s,r,a,X,v,m,h,.nil,w,l.walk⟩⟩
    obtain ⟨a,X,v,m,h,_⟩ := e
    exact ⟨⟨s,p,r,a,X,v,m,h,w,.nil,l.walk⟩⟩
  obtain ⟨f⟩ := fork
  exact (Strata.cofinal T solve p f).mp large

theorem internal_line (rank : Bound T 1) (inside : Internal T p)
    (u : EffectWalk (Tail.edge T) p p w) (e : wordEffect w = intVec c)
    (hx : Reach (system T) p x) (hy : Reach (system T) p y) (i : Fin d) :
    OnLine x y c i := by
  obtain ⟨l,r,a,h,_,t,ret'⟩ := inside
  obtain ⟨v,ret⟩ := t
  intro j
  have aux (z) (hz : Reach (system T) p z) :
      (a j + (z j : Int) + wordEffect v j) * (c i : Int) =
      (a i + (z i : Int) + wordEffect v i) * (c j : Int) := by
    have edge : Tail.edge T l r (addEffect a (intVec z)) :=
      .inr ⟨p,a,z,h.symm,.start (.inl hz),rfl⟩
    have g := common_line rank (.cons edge ret) u i j
    rw [wordEffect_cons,e] at g
    exact g
  have a₁ := aux x hx
  have a₂ := aux y hy
  apply Int.ofNat_inj.mp
  simp only [Int.add_mul,Int.natCast_add,Int.natCast_mul] at a₁ a₂ ⊢
  omega

end AckermannBVASS.Joint.Effective.Geometric
