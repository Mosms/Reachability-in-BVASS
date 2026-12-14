import PaymentLimit
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

def returnIndex (s : Nat) := s*(rayLimit s*(s+1)+2)
def returnLength (s : Nat) := rayCost s (returnIndex s)+s
def returnSearch (s : Nat) :=
  s+returnIndex s+returnLength s+(s+returnIndex s*s+returnLength s*s+s)

theorem return_elem : Elementary id returnSearch := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have a : Elementary id baseFactor := by unfold baseFactor; elem_nat
  have b : Elementary id rayLimit := by unfold rayLimit; elem_nat
  have u : Elementary id returnIndex := by unfold returnIndex; elem_nat
  have v : Elementary id returnLength := by unfold returnLength rayCost; elem_nat
  unfold returnSearch; elem_nat

theorem ray_return (ht : TableSize s T) (small : SmallRay s R)
    (data : RayResource s sel T p H R.base R.step b) (high : ∀ j, B ≤ data.y j)
    (pos : 0 < m₀) (ms : m₀ ≤ s) :
    let ret := returnAt solve R.base R.step m₀ B pos R.run (returns R B)
    ret.k ≤ returnSearch s ∧ ret.M ≤ returnSearch s := by
  let n := m₀*(rayLimit s*(s+1)+2)
  have hi : rayLimit s*(s+1)+2 ≤ n := Nat.le_mul_of_pos_left _ pos
  have lo : n ≤ returnIndex s := Nat.mul_le_mul_right _ ms
  have large : rayLimit s*(norm R.base+1) ≤ rayLimit s*(s+1) := Nat.mul_le_mul_left (rayLimit s) (Nat.succ_le_succ small.base)
  obtain ⟨⟨w,len,path,tr⟩,_⟩ := ray_run (k := n) (by omega) data
  have len' : w.length ≤ returnLength s := by
    apply Nat.le_trans len
    unfold returnLength rayCost; width_mono
  have sk : s ≤ returnSearch s := by unfold returnSearch; omega
  have nk : n ≤ returnSearch s := by unfold returnSearch; omega
  have wk : w.length ≤ returnSearch s := by unfold returnSearch; omega
  have walk : EffectWalk (Executable.graph solve T (returnSearch s)).edge p p w := by
    apply graph_walk ht path (b := s+returnIndex s*s) _ sk
    · have := Nat.mul_le_mul_right s len'
      unfold returnSearch; omega
    intro j
    have out := congrFun tr.output j
    have a := Nat.le_trans (norm_covers R.base j) small.base
    have u := Nat.mul_le_mul lo (Nat.le_trans (norm_covers R.step j) small.step)
    simp only [intVec,addEffect,add,nsmul] at out
    omega
  exact return_hit pos R.run (returns R B) high (Nat.le_trans data.normY sk)
    (small_up small.run sk) (small_up data.run sk) walk tr (by omega) (Nat.dvd_mul_right ..) nk wk

theorem return_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Seeded T →
      let H := (Inventory.data T paths g o).H
      let solve := Family.solver (d := d) paths
      ∀ {r} (C : Dimension.Core T r H) (A : Output id T (need C solve)), MarkSize s A →
      ∀ (R : Ray C solve p), SmallRay s R → ∀ {B m₀}, B ≤ s → m₀ ≤ s → ∀ pos : 0 < m₀,
        let ret := returnAt solve R.base R.step m₀ B pos R.run (returns R B)
        let lim := budget (max 2 D) k s
        ret.k ≤ lim ∧ ret.M ≤ lim := by
  obtain ⟨i,f⟩ := ray_resource h
  obtain ⟨j,b⟩ := return_elem
  refine ⟨i+j,?_⟩
  intro s d q T g o p ht seeded H solve r C A ma R small B m₀ bs ms pos
  obtain ⟨data,high⟩ := f g o p ht seeded C A ma small.step R.strict
    (Dimension.charge C R.run) R.hit
  let X := budget (max 2 D) i s
  have sx : s ≤ X := LinearBVASS.grow ..
  obtain ⟨k,m⟩ := ray_return (ht.up sx) (small.up sx) data
    (fun j => Nat.le_trans bs (high j)) pos (Nat.le_trans ms sx)
  have lim : returnSearch X ≤ budget (max 2 D) (i+j) s := Nat.le_trans (b X) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent _ (Nat.le_refl _)))
  exact ⟨Nat.le_trans k lim,Nat.le_trans m lim⟩
end AckermannBVASS.Joint.Effective.Geometric
