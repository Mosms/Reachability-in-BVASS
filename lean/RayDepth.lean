import LabelFilter
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

def depthSize (s : Nat) := (2+(s+s)*(2*s+2+1)^s+(1+s*s*s))^(12*2^s)

theorem depth_elem : Elementary id (fun s => 2^depthSize s) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  unfold depthSize; elem_nat

theorem depth_size (ht : TableSize s T) (rows : DualSize s H) (b : R.budget ≤ s) :
    R.depth ≤ depthSize s := by
  have ds := ht.dim
  have qs := ht.states
  have loss := loss_size ht
  have n : (Ray.rows (H := H)).length ≤ s := by
    rw [Ray.rows,List.length_map]; exact rows.len
  have l : (Paint.box (q+q) (Ray.rows (H := H)).length R.budget).length ≤
      (s+s)*(2*s+2+1)^s := by
    unfold Paint.box
    rw [Flat.flat_length _ _ (n := (2*R.budget+2+1)^(Ray.rows (H := H)).length)
      (fun _ => by rw [List.length_map,Small.box_length]),List.length_finRange]
    apply Nat.mul_le_mul (Nat.add_le_add qs qs)
    exact Nat.le_trans (Nat.pow_le_pow_left (show 2*R.budget+2+1 ≤ 2*s+2+1 by omega) _)
      (Nat.pow_le_pow_right (by omega) n)
  have zeroBound : norm (zero d) ≤ 0 := norm_upper _ (fun _ => Nat.le_refl _)
  unfold Ray.depth Paint.bound cutoff depthSize
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) ds)))

theorem DualSize.up (u : DualSize s H) (l : s ≤ t) : DualSize t H :=
  ⟨Nat.le_trans u.len l,fun z m i => Nat.le_trans (u.row z m i) l⟩

theorem SmallRay.up (u : SmallRay s R) (l : s ≤ t) : SmallRay t R :=
  ⟨Nat.le_trans u.base l,Nat.le_trans u.step l,small_up u.run l⟩

theorem SmallRay.sum (u : SmallRay s R) : norm (add R.base R.step) ≤ s+s :=
  norm_upper _ (fun j => Nat.add_le_add (Nat.le_trans (norm_covers _ j) u.base)
    (Nat.le_trans (norm_covers _ j) u.step))

theorem depth_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m r} {T : Table D d q} {H : Fin m → Effect d}
      (g : Dimension.Strong T) (o : Fin q) (side : Residue.side T o)
      (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      TableSize s T → DualSize s H →
      let solve := Family.solver (d := d) paths
      let N := network solve g o side cof gen
      ∀ (bin : Binary (system T)) (live : SideLeaves T) (rank : Dimension.Bound T (r+1))
        (tour : Directions.Tour N),
      let C : Dimension.Core T r H := ⟨bin,live,rank,N,tour,gen⟩
      ∀ {p} (R : Ray C solve p), SmallRay s R → 2^R.depth ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := range_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s+s*(s*(s+s))) := by elem_nat
  obtain ⟨j,b⟩ := y
  obtain ⟨k,z⟩ := x.times (x.plus x)
  obtain ⟨l,v⟩ := depth_elem
  refine ⟨j+i+k+l,?_⟩
  intro s d q m r T H g o side cof gen ht rows solve N bin live rank tour C p R small
  let X := budget (max 2 D) j s
  let Y := budget (max 2 D) i X
  let Z := budget (max 2 D) k Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have sy := Nat.le_trans sx xy
  have sz := Nat.le_trans sy yz
  have cut (a) (mem : a ∈ Ray.rows (H := H)) : R.cutoffAt a ≤ Y+Y := by
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
    have mag := rows.row _ m
    have r₀ := f g o side cof gen (ht.up sx) (fun j => Nat.le_trans (mag j) sx) (Nat.zero_le X)
    have val := Nat.le_trans (dot_size mag (x := intVec (add R.base R.step)) (t := s+s)
      (fun j => by simpa [intVec] using Nat.le_trans (norm_covers _ j) small.sum))
      (Nat.mul_le_mul_right _ ht.dim)
    have big : s+s*(s*(s+s)) ≤ X := Nat.le_trans (b s)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
    change rangeBound (routing solve N) solve t.val (Restrict.ceiling t.val 0) ≤ Y at r₀
    change rangeBound (routing solve N) solve t.val _ ≤ _
    unfold rangeBound at r₀ ⊢
    omega
  have lim : R.budget ≤ Z := by
    have len : (Ray.rows (H := H)).length ≤ Y := by
      rw [Ray.rows,List.length_map]; exact Nat.le_trans rows.len sy
    exact Nat.le_trans (PlaneRank.sum_map _ _ cut) (Nat.le_trans (Nat.mul_le_mul_right _ len)
      (Nat.le_trans (z Y) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (depth_size (ht.up sz) (rows.up sz) lim))
    (Nat.le_trans (v Z) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (subsequent _ (subsequent _ (Nat.le_refl _))))))
end AckermannBVASS.Joint.Effective.Geometric
