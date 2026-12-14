import WaveResidue
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}

variable {H R : Nat} {F₀ : Sets D d q}

def hasTrees (T : Table D d q) (A : Sets D d q) (H : Nat) :=
  ∀ p x, (Height.roots T H p).atVec x → Z A p x

theorem residue_gap {a b m : Int} (pos : 0 < m) (eq : b % m = a % m) (le : b ≤ a) :
    ∃ n : Nat, a = b+n*m := by
  obtain ⟨z,h⟩ := Int.dvd_iff_emod_eq_zero.mpr
    (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq.symm)
  have nn : 0 ≤ z := by
    apply Classical.byContradiction
    intro no
    have t := Int.mul_neg_of_pos_of_neg pos (show z < 0 by omega)
    omega
  refine ⟨z.toNat,?_⟩
  rw [Int.toNat_of_nonneg nn,Int.mul_comm z]
  omega

def capVec (x : Vec d) (s : Nat) : Vec d := fun i => min (x i) s

theorem cap_norm (x : Vec d) (s : Nat) : norm (capVec x s) ≤ s :=
  norm_upper _ (fun _ => Nat.min_le_right ..)

theorem cap_self (x : Vec d) (s : Nat) : dominates x (capVec x s) :=
  fun _ => Nat.min_le_left ..

theorem proxy_edge (ht : TableSize W T) (ws : W ≤ s)
    (roots : RootSample T s H) (labels : LabelSample D d s H)
    (seed : hasTrees T F₀ H) (safe : Safe T F₀)
    (e : feeds T F₀ p r a) (i : Fin d) (pos : 0 < M) (ms : M ≤ s) :
    ∃ v, priced (feeds T F₀) (W+H+H) p r v ∧ (v i % M = a i % M) ∧
      (a i ≤ v i ∨ (s : Int) ≤ v i + W) := by
  rcases (feeds_iff ..).mp e with u | ⟨j,b,x,pair,hx,rfl⟩
  · obtain ⟨t,m,l,k,x,hx,rfl⟩ := (singles_spec ..).mpr u
    have h := (table_rows ht).1
    obtain ⟨v,hv,dom,small,eq⟩ := labels t.label ((h.label _ m).up ws)
      i M pos ms _ _ (cap_norm x s) hx (cap_self _ _)
    refine ⟨_,⟨(feeds_iff ..).mpr (.inl ((singles_spec ..).mp
      ⟨t,m,l,k,v,hv,rfl⟩)),?_⟩,?_,?_⟩
    · intro j; have := h.update _ m j; have := Nat.le_trans (norm_covers v j) small
      simp only [addEffect,intVec]; omega
    · simp only [addEffect,intVec]; rw [Int.add_emod,eq,← Int.add_emod]
    have := h.update _ m i
    have := dom i
    simp only [capVec,addEffect,intVec] at this ⊢; omega
  obtain ⟨t,m,l,k,y,hy,rfl⟩ := (twins_spec ..).mpr pair
  have h := (table_rows ht).2 j
  obtain ⟨v,hv,dv,sv,ev⟩ := labels t.label ((h.label _ m).up ws)
    i M pos ms _ _ (cap_norm y s) hy (cap_self _ _)
  obtain ⟨w,hw,dw,sw,ew⟩ := roots i j M pos ms _ _ (cap_norm x s)
    (safe j x hx) (cap_self _ _)
  refine ⟨_,⟨(feeds_iff ..).mpr (.inr ⟨j,_,w,(twins_spec ..).mp
    ⟨t,m,l,k,v,hv,rfl⟩,seed j w hw,rfl⟩),?_⟩,?_,?_⟩
  · intro j; have := h.update _ m j; have := Nat.le_trans (norm_covers v j) sv
    have := Nat.le_trans (norm_covers w j) sw
    simp only [addEffect,intVec]; omega
  · simp only [addEffect,intVec]
    rw [Int.add_emod,Int.add_emod (t.edge.update i),ev,ew,← Int.add_emod (t.edge.update i),← Int.add_emod]
  have := h.update _ m i
  have a₁ := dv i
  have a₂ := dw i
  simp only [capVec,addEffect,intVec] at a₁ a₂ ⊢; omega

end AckermannBVASS.Joint.Effective.Geometric
