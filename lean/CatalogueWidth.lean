import FinishWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank
variable {T : Table D d q}


structure EntriesSize (s : Nat) (L : List (Entry (grammar (system T) Z))) : Prop where
  count : L.length ≤ s
  fields : ∀ e ∈ L, norm e.base ≤ s ∧ e.certificate.M ≤ s

structure RaySize (s : Nat) (R : Catalogue T) : Prop where
  height : R.H ≤ s
  border : ∀ p, Width s (R.boundary p)
  entries : EntriesSize (T := T) s R.entries

theorem catalogue_width {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} {R : Catalogue T},
      TableSize s T → RaySize s R → ∀ (le : d ≤ D) (bin : Binary (system T)) p,
        Width (budget (max 2 D) k s)
          ((Reindex.finish (Family.solver paths) le T bin (Batch.split (Marks.interior R))).form p) := by
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨a,f⟩ := (LinearBVASS.fixed 2).plus (max_width.plus x)
  obtain ⟨k,g⟩ := finish_width h
  refine ⟨a+k,?_⟩
  intro s d q T R ht hr le bin p
  let B := budget (max 2 D) a s
  have sb : s ≤ B := LinearBVASS.grow ..
  have g₀ : 2+(maxWidth s+s) ≤ B := Nat.le_trans (f s)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  apply Width.up (g (ht.up sb) _ le bin p) (subsequent k (Nat.le_refl B))
  constructor
  · intro z
    change Width B (Batch.zone T R.H R.boundary z)
    apply Width.up _ g₀
    apply Width.union [Height.roots T R.H z,R.boundary z] id
    intro y m
    rcases List.mem_cons.mp m with rfl | m
    · exact (roots_size ht hr.height z).up (Nat.le_add_right ..)
    obtain rfl := List.mem_singleton.mp m
    exact (hr.border z).up (Nat.le_add_left ..)
  · simp only [Batch.split,Marks.interior,List.length_map]
    exact Nat.le_trans hr.entries.count sb
  intro y m
  obtain ⟨c,mc,rfl⟩ := List.mem_map.mp m
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp mc
  have he := hr.entries.fields e me
  exact ⟨Nat.le_trans he.1 sb,Nat.le_trans he.2 sb⟩

def RayBound (P : Scheme.Nonzero D) (maker : Patterns.Make D) :=
  ∀ {d i r} (le : d+1 ≤ D) (lower : Lower D (d+1) r), 1 ≤ r →
    max 2 D ≤ i → WidthAtLevel i lower →
    ∃ k, ∀ {s q} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T →
      let paths : Family.Paths D := Scheme.paths P
      let solve := Family.solver (d := d+1) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        RaySize (budget i k s) (Patterns.compileRays C solve lower A (maker le solve C))

theorem preserves_width {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    (hd : 2 ≤ D) {maker : Patterns.Make D} (rays : RayBound P maker) :
    PreservesWidth P (SideLayers.useOne (Patterns.rankedBranches (generate P) maker)) := by
  intro d i r le fb low hr di ctrl
  have lim : max 2 D ≤ i := by omega
  obtain ⟨k,rw⟩ := rays le low hr lim ctrl
  obtain ⟨a,cost⟩ := ctrl
  obtain ⟨b,sib⟩ := ranked_budget h a
  obtain ⟨j,finish⟩ := catalogue_width h
  refine ⟨b+k+j,?_⟩
  cases r with
  | zero => omega
  | succ r =>
    intro s q T bin g live cof pair rank ht p
    let solve := Family.solver (d := d+1) (Scheme.paths P)
    let o := Dimension.pick solve T pair
    let G := supply T bin (Scheme.paths P) g o.val
    have bank := sib g o.val lim le ht rank bin o.property (cof o.val) G.gen G.tour live low
      (fun s _ => cost s)
    have sb := LinearBVASS.grow i b s
    have sk := LinearBVASS.grow i k (budget i b s)
    have rr := rw g o.val (ht.up sb) bin live rank o.property (cof o.val) _ (trim_size bank)
    apply Width.up (finish (ht.up (Nat.le_trans sb sk)) rr le bin p)
    apply Nat.le_trans (mono lim (Nat.le_refl _) (Nat.le_refl _))
    exact subsequent _ (subsequent _ (Nat.le_refl _))
end AckermannBVASS.Joint.Effective.Geometric
