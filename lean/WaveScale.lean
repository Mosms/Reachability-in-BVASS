import WaveProxy
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


theorem raise_trees (h : hasTrees T A H) (l : n ≤ H) : hasTrees T A n := by
  intro p x g
  obtain ⟨t,rt,v,len⟩ := (Height.roots_spec ..).mp g
  exact h p x ((Height.roots_spec ..).mpr ⟨t,rt,v,Nat.le_trans len l⟩)

def waveInput (W : Nat) := W+W*W+1
def waveAmp (W H : Nat) := W+H+H
def waveCap (W H : Nat) := (W+1)*waveAmp W H
def waveDemand (W H : Nat) := W + highCut (waveCap W H) + waveCap W H + waveInput W

def Rich (T : Table D d q) (s H : Nat) :=
  RootSample T s H ∧ LabelSample D d s H

theorem rich_cost (paths : Family.Paths D) (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → Binary (system T) →
      Rich T s (budget (max 2 D) k s) := by
  obtain ⟨a,f⟩ := root_sample paths h
  obtain ⟨b,g⟩ := label_sample paths h
  refine ⟨a+b,?_⟩
  intro s d q T size bin
  constructor
  · intro i p M pos ms v x vs hx dom
    obtain ⟨y,t,u,w,r⟩ := f size bin i p M pos ms v x vs hx dom
    obtain ⟨l,rt,hv,len⟩ := (Height.roots_spec ..).mp t
    have le := mono (Nat.le_refl (max 2 D)) (Nat.le_add_right a b) (Nat.le_refl s)
    exact ⟨y,(Height.roots_spec ..).mpr ⟨l,rt,hv,Nat.le_trans len le⟩,u,Nat.le_trans w le,r⟩
  intro G wd i M pos ms v x vs hx dom
  obtain ⟨y,t,u,w,r⟩ := g size.ambient size.dim G wd i M pos ms v x vs hx dom
  exact ⟨y,t,u,Nat.le_trans w (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)),r⟩

theorem rich_wave {H R : Nat} (ht : TableSize W T) (i₀ : Fin d)
    (rank : Bound T 1) (safe : Safe T A)
    (lo : Rich T (waveInput W) H) (hi : Rich T (waveDemand W H) R)
    (hr : H ≤ R) (sr : waveDemand W H ≤ R)
    (init : hasTrees T A R) : WaveData T A W (waveAmp W R) := by
  have cost (F : Sets D d q) (t) (m : t ∈ extendRows T id F) (j) :
      -(W : Int) ≤ t.edge.update j := by
    rcases List.mem_append.mp m with l | r
    · have := (table_rows ht).1.update _ l j; omega
    obtain ⟨s,_,u⟩ := List.mem_flatMap.mp r
    obtain ⟨w,h,rfl⟩ := List.mem_map.mp u
    have := ((table_rows ht).2 s).update w h j
    simp only [joinSide]; omega
  refine ⟨safe,rank,cost,?_⟩
  intro G sg sub
  have seed : hasTrees T G R := fun p x h => sub p x (init p x h)
  have one : 0 < waveInput W := Nat.succ_pos _
  have ws : W ≤ waveInput W := by unfold waveInput; omega
  have wd : waveInput W ≤ waveDemand W H := Nat.le_add_left ..
  have proxy := fun {p r a} (e : feeds T G p r a) (i : Fin d) =>
    proxy_edge ht ws lo.1 lo.2 (raise_trees seed hr) sg e i (Nat.succ_pos 0) one
  refine ⟨waveAmp W H,fun _ _ _ e => feeds_safe sg e,?_,by unfold waveAmp; omega,
    by unfold waveAmp; omega,?_,?_,?_⟩
  · rintro _ _ _ ⟨t,m,_,_,v,_,rfl⟩ j
    have := cost G t m j; simp only [addEffect,intVec]; omega
  · intro p r a e
    obtain ⟨v,h,_⟩ := proxy e i₀
    exact ⟨v,h⟩
  · intro p r a e i big
    obtain ⟨v,h,_,l⟩ := proxy e i
    refine ⟨v,h,?_⟩
    have := Nat.mul_le_mul_right W ht.states
    unfold waveAmp at big
    unfold waveInput at l wd
    omega
  intro p r a e i big m pos cap
  have small : (q+1)*waveAmp W H ≤ waveCap W H :=
    Nat.mul_le_mul_right _ (Nat.succ_le_succ ht.states)
  have lim : waveCap W H ≤ waveDemand W H := by unfold waveDemand; omega
  obtain ⟨v,h,eq,l⟩ := proxy_edge ht (Nat.le_trans ws wd) hi.1 hi.2 seed sg e i
    (by omega : 0 < m.toNat) (by omega)
  rw [Int.toNat_of_nonneg (Int.le_of_lt pos)] at eq
  have vv := h.2 i
  unfold waveAmp at big
  refine ⟨v,h,?_,residue_gap pos eq (by omega)⟩
  have cut : highCut ((q+1)*waveAmp W H) ≤ highCut (waveCap W H) := by
    unfold highCut; width_mono
  unfold waveDemand at sr l
  omega

end AckermannBVASS.Joint.Effective.Geometric
