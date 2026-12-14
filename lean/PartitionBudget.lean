import PartitionSize
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Rank Tail Eliminate Small
variable {T : Table D d q} {L : List (Mark q d)}

variable {H : Fin m → Effect d} {sel : Fin n → Fin d} {w a : Vec d} {b : Vec n} {p : Fin q}

variable {solve : Unary.Solver D d} {C : Dimension.Core T r H}
  {L₀ : LinearChart d}

theorem MarkSize.up {A : Output id T w} (ma : MarkSize s A) (st : s ≤ t) : MarkSize t A :=
  ⟨Nat.le_trans ma.length st,fun z m => Nat.le_trans (ma.small z m) st,
    fun p => (ma.failure p).up st⟩

theorem start_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (g : Dimension.Strong T) (o p : Fin q),
      TableSize s T → Seeded T →
      let H := (Inventory.data T paths g o).H
      let solve := Family.solver (d := d) paths
      ∀ {r} (C : Dimension.Core T r H) (A : Output id T (need C solve)), MarkSize s A →
        StartBound s (budget (max 2 D) k s) C solve p := by
  obtain ⟨i,f⟩ := ray_resource h
  obtain ⟨j,u⟩ := ray_factor
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨k,w⟩ := x.plus (x.times x)
  refine ⟨k+i+j,?_⟩
  intro s d q T g o p ht seeded H solve r C A ma a y small strict good ex
  have inc : s+s*s ≤ budget (max 2 D) k s := Nat.le_trans (w s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have big := Nat.le_trans (Nat.le_add_right ..) inc
  obtain ⟨R,_⟩ := f g o p (ht.up big) seeded C A (ma.up big)
    (Nat.le_trans small (Nat.le_trans (Nat.le_add_left ..) inc)) strict (ray_coset good) good.2.1
  obtain ⟨idx,tree⟩ := start_linear solve ex R
  have le : rayFactor (budget (max 2 D) i (budget (max 2 D) k s)) ≤ budget (max 2 D) (k+i+j) s :=
    Nat.le_trans (u _) (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (subsequent _ (Nat.le_refl _))))
  exact ⟨Nat.le_trans idx (Nat.mul_le_mul_right _ le),small_up tree (Nat.mul_le_mul_right _ le)⟩

theorem partition_budget {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q r} {T : Table D d q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Seeded T →
      let solve := Family.solver (d := d) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        ∀ p, PartsSize C solve p A (budget (max 2 D) k s) := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,g₀⟩ := network_cost h
  obtain ⟨k,w⟩ := Pump.threshold_cost h
  obtain ⟨l,u⟩ := pieces_cost h
  obtain ⟨n,v⟩ := start_budget h
  obtain ⟨m,b⟩ := part_elementary
  let J := i+j+k
  refine ⟨J+l+n+m,?_⟩
  intro s d q r T g o ht seeded solve bin live rank side cof G N C A ma p
  let X := budget (max 2 D) J s
  let Y := budget (max 2 D) l X
  let Z := budget (max 2 D) n Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have inc (a) (le : a ≤ J) : budget (max 2 D) a s ≤ X :=
    mono (Nat.le_refl _) le (Nat.le_refl _)
  obtain ⟨_,count,mag,_⟩ := f g o p ht
  have ii := inc i (by unfold J; omega)
  have base (a) := Nat.le_trans (g₀ g o side cof G.gen ht p a) (inc j (by unfold J; omega))
  have demand : norm (need C solve) ≤ X := norm_upper _ (fun _ =>
    Nat.le_trans (w g o ht bin N G.tour (positive N)) (inc k (by unfold J; omega)))
  obtain ⟨charts,dual⟩ := u (ht.up sx) (Nat.le_trans count ii)
    (fun a b => Nat.le_trans (mag a b) ii) base demand (ma.up sx) p
  have sy := Nat.le_trans sx xy
  have start : StartBound Y Z C solve p := v g o p (ht.up sy) seeded C A (ma.up sy)
  obtain ⟨len,ok⟩ := parts_size (Nat.le_trans ht.dim sy) dual start charts
  have lim : partTotal Y Z ≤ budget (max 2 D) (J+l+n+m) s :=
    Nat.le_trans (part_total yz (Nat.le_refl Z)) (Nat.le_trans (b Z)
      (Nat.le_trans (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
        (subsequent _ (subsequent _ (subsequent _ (Nat.le_refl _))))))
  exact ⟨Nat.le_trans len lim,fun z m => part_up (ok z m) lim⟩
end AckermannBVASS.Joint.Effective.Geometric
