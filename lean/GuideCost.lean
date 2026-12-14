import PaymentBudget
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings LabelWord Patterns Rank Restrict Executable
variable {T : Table D d q}


variable {H : Fin m → Effect d} {C : Dimension.Core T r H}
  {solve : Unary.Solver D d} {p : Fin q} {R : Ray C solve p}
  {A : Output id T (need C solve)} {sched : Patterns.Schedule C solve}

structure GuideSize (s : Nat) (G : Guide T) : Prop where
  height : G.k ≤ s
  path : ∀ i j, wordMagnitude (G.path i j).val ≤ s
  tree : ∀ i, norm (G.tree i).val ≤ s

theorem guide_test (ht : TableSize s T) (bound : height T ≤ s)
    (conn : Joint.Strong (Executable.graph solve T s))
    (root : ∀ i x, Height.witness solve (Store.bounded T i) = some x → norm x ≤ s)
    (C : Dimension.Core T r H) : GuideSize (s+q*(d*(s+s))) (guide C solve) := by
  let test := fun k => Joint.Effective.strong (Executable.graph solve T k)
  have hit : test s = true := (Joint.Effective.strong_spec ..).mpr conn
  let n := seek test ⟨_,hit⟩
  have ns : n.val ≤ s := seek_le test _ hit
  constructor
  · change max n.val (height T) ≤ _; omega
  · intro p r
    let z := Joint.route (Executable.graph solve T n.val) p r
      ((Joint.Effective.strong_spec ..).mp n.property)
    have len : z.val.length ≤ q := z.property.1
    apply Nat.le_trans (graph_word_weight ht z.property.2)
    apply Nat.le_trans _ (Nat.le_add_left ..)
    width_mono
  intro i
  unfold guide
  dsimp only
  split
  · rename_i bad
    obtain ⟨x,h,_⟩ := C.net.cofinal i (zero d)
    have t := (Height.witness_spec solve (Store.bounded T i)).mpr (Store.productive solve h)
    rw [bad] at t; contradiction
  rename_i x ok
  exact Nat.le_trans (root i x ok) (Nat.le_add_right ..)

def guideMax (s : Nat) := s+s*s+s

theorem guide_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q m r} {T : Table D d q} {H : Fin m → Effect d},
      TableSize s T → ∀ C : Dimension.Core T r H,
      GuideSize (budget (max 2 D) k s) (guide C (Family.solver paths)) := by
  obtain ⟨i,f⟩ := Pump.net_bound h
  obtain ⟨j,z⟩ := roots_cost h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,v⟩ := x.plus max_height
  have a : Elementary id guideMax := by unfold guideMax; elem_nat
  obtain ⟨l,w⟩ := a
  have u : Elementary id (fun s : Nat => s+s*(s*(s+s))) := by elem_nat
  obtain ⟨t,e⟩ := u
  refine ⟨k+(i+j)+l+t,?_⟩
  intro s d q m r T H ht C
  let B := budget (max 2 D) k s
  let R := budget (max 2 D) (i+j) B
  let X := budget (max 2 D) l R
  let solve := Family.solver (d := d) paths
  have sb : s ≤ B := LinearBVASS.grow ..
  have br : B ≤ R := LinearBVASS.grow ..
  have rx : R ≤ X := LinearBVASS.grow ..
  have sx := Nat.le_trans sb (Nat.le_trans br rx)
  have ir : budget (max 2 D) i B ≤ R := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have jr : budget (max 2 D) j B ≤ R := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have high : Height.bound T (zero d) ≤ B :=
    Nat.le_trans (bound_size ht _ (norm_upper _ (fun _ => Nat.zero_le _)))
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (v s)
        (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  have dep : depth T ≤ B := Nat.max_le.mpr ⟨Nat.le_trans ht.states sb,high⟩
  have root (i x) (eq : Height.witness solve (Store.bounded T i) = some x) : norm x ≤ X := by
    obtain ⟨c,m,rfl⟩ := Option.map_eq_some_iff.mp eq
    obtain ⟨v,t,rfl⟩ := List.mem_map.mp (List.mem_of_mem_head? m)
    exact Nat.le_trans ((z (ht.up sb) high i).2 v t).2.1 (Nat.le_trans jr rx)
  have conn : Joint.Strong (Executable.graph solve T X) := by
    intro p q
    obtain ⟨_,b⟩ := C.net.back p
    obtain ⟨a,h⟩ := (connect_spec ..).mp (route_valid solve ⟨_,b.append (C.net.out q)⟩)
    obtain ⟨path,vol⟩ := f (ht.up sb) dep a h
    have L : guideMax R ≤ X := Nat.le_trans (w R) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
    refine ⟨_,graph_walk ht path (b := R) ?_ (Nat.le_trans ir rx) ?_⟩
    · intro j
      have ab := Nat.le_trans (wordEffect_abs_le _ j) (Nat.le_trans (Nat.le_add_left ..)
        (Nat.le_trans vol ir))
      omega
    have sr := Nat.le_trans sb br
    have len := Nat.le_trans (Nat.le_add_right ..) (Nat.le_trans vol ir)
    apply Nat.le_trans _ L
    unfold guideMax; width_mono
  have ok := guide_test (ht.up sx) (Nat.le_trans high (Nat.le_trans br rx)) conn root C
  have limit : X+q*(d*(X+X)) ≤ budget (max 2 D) (k+(i+j)+l+t) s := by
    apply Nat.le_trans _ (subsequent _ (subsequent _ (subsequent _ (Nat.le_refl B))))
    have := Nat.le_trans ht.dim sx
    have := Nat.le_trans ht.states sx
    apply Nat.le_trans _ (Nat.le_trans (e X) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
    change _ ≤ X+X*(X*(X+X))
    width_mono
  exact ⟨Nat.le_trans ok.height limit,fun i j => Nat.le_trans (ok.path i j) limit,
    fun i => Nat.le_trans (ok.tree i) limit⟩
end AckermannBVASS.Joint.Effective.Geometric
