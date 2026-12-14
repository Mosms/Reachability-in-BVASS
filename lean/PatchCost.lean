import PatchInput
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory Scheme Charts Eliminate Invariant
variable {H : Fin m → Effect d}

theorem filters_size {y : Vec d} (ds : d ≤ s) (h : DualSize s H) (b : norm y ≤ s) :
    Sized (s*2+1+(s*2+1)+1) ((Charts.above y).and (filterRows H)) := by
  apply Sized.join
  · constructor
    · apply Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
      rw [List.length_finRange]; omega
    apply allOk; intro j _
    constructor
    · change (Int.ofNat _).natAbs ≤ _
      simpa using Nat.le_trans (norm_covers y j) (show norm y ≤ s*2+1 by omega)
    intro i
    simp only [coordinateRow,Int.natAbs_neg]
    split <;> simp
  constructor
  · apply Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ h.len)
  apply allOk; intro z m
  constructor
  · exact Nat.zero_le _
  intro j
  change (-z.val j).natAbs ≤ _
  rw [Int.natAbs_neg]
  exact Nat.le_trans (h.row z m j) (by omega)

structure ChartsSize (s : Nat) (L : LinearPresentation d) : Prop where
  count : L.length ≤ s
  chart : ∀ c ∈ L, QE.ChartBound s c

theorem patch_cost : ∃ k, ∀ {s d m} {H : Fin m → Effect d} {a : Effect d} {y : Vec d},
    d ≤ s → m ≤ s → (∀ i j, (H i j).natAbs ≤ s) → (∀ i, (a i).natAbs ≤ s) →
    DualSize s H → norm y ≤ s → ChartsSize (budget 2 k s) (patch H a y) := by
  obtain ⟨k,f⟩ := QE.arithmetic_bound
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have z : Elementary id (fun s => patchSize s+(s*2+1+(s*2+1)+1)+1) := by
    unfold patchSize; elem_nat
  obtain ⟨j,g⟩ := z
  refine ⟨j+k,?_⟩
  intro s d m H a y ds ms h b rows ys
  have u := (equations_size ds ms h b).join ((filters_size ds rows ys).rename
    (f := Fin.castAdd (m+m)) (fun _ _ e => Fin.ext (congrArg (@Fin.val (d+(m+m))) e)))
  have big := g s
  change patchSize s+(s*2+1+(s*2+1)+1)+1 ≤ budget 2 j s at big
  have l := u.up big
  unfold patchSize at big
  obtain ⟨_,len,ok⟩ := f _ (by omega) l.1 l.2
  unfold budget; rw [iterate_add]
  constructor
  · rw [patch,proj,List.length_map]; exact len
  intro t mt
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mt
  obtain ⟨cl,cb,cp⟩ := ok c mc
  refine ⟨by simpa [budget] using cl,fun j => cb (j.castAdd _),?_⟩
  intro p m
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
  exact fun j => cp _ hp (j.castAdd _)

theorem pieces_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d m q} {T : Table D d q} {H : Fin m → Effect d} {a : Effect d} {b : Vec d}
      {A : Siblings.Output id T b}, TableSize s T → m ≤ s →
      (∀ i j, (H i j).natAbs ≤ s) → (∀ i, (a i).natAbs ≤ s) → norm b ≤ s → MarkSize s A →
      ∀ p, ChartsSize (budget (max 2 D) k s) (pieces H a (Family.solver paths) A p) ∧
        DualSize (budget (max 2 D) k s) H := by
  obtain ⟨i,g⟩ := early_budget h
  obtain ⟨j,f⟩ := dual_size
  obtain ⟨k,w⟩ := patch_cost
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨r,e⟩ := x.times x
  refine ⟨i+j+k+r,?_⟩
  intro s d m q T H a b A ht ms mag am bm small p
  let X := budget (max 2 D) (i+j) s
  let Y := budget (max 2 D) (i+j+k) s
  let Z := budget (max 2 D) (i+j+k+r) s
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have yz : Y ≤ Z := mono (Nat.le_refl _) (by omega) (Nat.le_refl _)
  have mul : X*Y ≤ Z := Nat.le_trans (Nat.mul_le_mul_right _ xy)
    (Nat.le_trans (e Y) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl Y))))
  have dual := f ht.dim ms mag
  have dx : budget 2 j s ≤ X := mono (Nat.le_max_left ..) (by omega) (Nat.le_refl _)
  have row : DualSize X H := ⟨Nat.le_trans dual.len dx,
    fun z m l => Nat.le_trans (dual.row z m l) dx⟩
  have early := UnaryPrune.sized_mono (g id b _ ht ht.dim bm small.length small.small)
    (show budget (max 2 D) i s ≤ X from mono (Nat.le_refl _) (by omega) (Nat.le_refl _))
  have patchOk (y : Vec d) (ok : norm y ≤ X) := w (Nat.le_trans ht.dim sx)
    (Nat.le_trans ms sx) (fun i j => Nat.le_trans (mag i j) sx) (fun i => Nat.le_trans (am i) sx) row ok
  have py : budget 2 k X ≤ Y := Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
    (subsequent _ (Nat.le_refl X))
  have xz := Nat.le_trans xy yz
  refine ⟨⟨?_,?_⟩,Nat.le_trans row.len xz,fun z m l => Nat.le_trans (row.row z m l) xz⟩
  · apply Nat.le_trans (flat_on _ _ (n := Y) ?_)
    · exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans (List.length_filter_le ..) early.1)) mul
    intro z m
    exact Nat.le_trans (patchOk _ (early.2 _ (List.mem_filter.mp m).1)).count py
  intro c mem
  obtain ⟨z,m,hc⟩ := List.mem_flatMap.mp mem
  obtain ⟨l,u,v⟩ := (patchOk _ (early.2 _ (List.mem_filter.mp m).1)).chart _ hc
  have lim := Nat.le_trans py yz
  exact ⟨Nat.le_trans l lim,fun j => Nat.le_trans (u j) lim,fun t m j => Nat.le_trans (v t m j) lim⟩
end AckermannBVASS.Joint.Effective.Geometric
