import SeedCost
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}
def SeededJobs (P : Scheme.Nonzero D) (maker : Patterns.Make D) :=
  ∃ k, ∀ {s d q r} (le : d+1 ≤ D) {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Seeded T →
      let paths : Family.Paths D := Scheme.paths P
      let solve := Family.solver (d := d+1) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        JobsSize (C := C) (solve := solve) (budget (max 2 D) k s) A (maker le solve C)


def SeededRays (P : Scheme.Nonzero D) (maker : Patterns.Make D) :=
  ∀ {d i r} (le : d+1 ≤ D) (lower : Lower D (d+1) r), 1 ≤ r →
    max 2 D ≤ i → WidthAtLevel i lower →
    ∃ k, ∀ {s q} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T → Seeded T →
      let paths : Family.Paths D := Scheme.paths P
      let solve := Family.solver (d := d+1) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        RaySize (budget i k s) (Patterns.compileRays C solve lower A (maker le solve C))

theorem seeded_rays {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    {maker : Patterns.Make D} (jobs : SeededJobs P maker) : SeededRays P maker := by
  obtain ⟨b,f⟩ := jobs
  obtain ⟨c,w⟩ := wall_width h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s*s+s+(2+(s+(s+s)))) := by elem_nat
  obtain ⟨e,final⟩ := y
  intro d i r le lower _ lim ctrl
  obtain ⟨a,u⟩ := ctrl
  refine ⟨b+c+a+e,?_⟩
  intro s q T g o ht seeded paths solve bin live rank side cof G N C A ma
  let X := budget (max 2 D) b s
  let Y := budget (max 2 D) c X
  let Z := budget i a Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have ready := f le g o ht seeded bin live rank side cof A ma
  have wallsOk := w g o side cof G.gen (ht.up sx) bin live rank G.tour lower (u Y)
  have border := border_size lower ready (fun p => (ma.failure p).up sx) wallsOk
  have ok := built_size lower ready border
  have zle : Z ≤ budget i (b+c+a) s := by
    apply subsequent
    apply Nat.le_trans (mono lim (Nat.le_refl _) (Nat.le_refl _))
    exact subsequent _ (mono lim (Nat.le_refl _) (Nat.le_refl _))
  have bound : X*X+X+(2+(X+(Y+Z))) ≤ budget i (b+c+a+e) s := by
    apply Nat.le_trans _ (subsequent _ zle)
    apply Nat.le_trans _ (Nat.le_trans (final Z) (mono (Nat.le_trans (Nat.le_max_left ..) lim)
      (Nat.le_refl _) (Nat.le_refl _)))
    have xz := Nat.le_trans xy yz
    change _ ≤ Z*Z+Z+(2+(Z+(Z+Z)))
    width_mono
  refine ⟨Nat.le_trans ok.height bound,fun p => (ok.border p).up bound,
    Nat.le_trans ok.entries.count bound,?_⟩
  intro z m
  obtain ⟨l,r⟩ := ok.entries.fields z m
  exact ⟨Nat.le_trans l bound,Nat.le_trans r bound⟩

theorem seeded_pass {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    (hd : 2 ≤ D) {maker : Patterns.Make D} (rays : SeededRays P maker) :
    PreservesWidth P (SideLayers.useOne (seededBranches P maker)) := by
  intro d i r le fb low hr di ctrl
  have lim : max 2 D ≤ i := by omega
  obtain ⟨k,rw⟩ := rays le low hr lim ctrl
  obtain ⟨v,prep⟩ := prefill_size h lim le ctrl
  obtain ⟨a,cost⟩ := ctrl
  obtain ⟨b,sib⟩ := ranked_budget h a
  obtain ⟨j,finish⟩ := catalogue_width h
  refine ⟨v+(b+k+j),?_⟩
  cases r with
  | zero => omega
  | succ r =>
    intro n q V bv gv lv cv pv rv hv p
    let s := budget i v n
    let S := prefill (Scheme.paths P) (Family.solver (Scheme.paths P)) V bv gv lv cv pv rv low
    let T := withLeaves V S.val
    have bin := seed_binary bv S.val
    have g := S.property.connected gv
    have live := S.property.live lv
    have cof := S.property.high cv
    have pair : ∃ p, Residue.side T p := pv.imp (fun _ x => (side_iff _).mpr x)
    have rank := S.property.rank rv
    have ht := prep bv gv lv cv pv rv hv
    let solve := Family.solver (d := d+1) (Scheme.paths P)
    let o := Dimension.pick solve T pair
    let G := supply T bin (Scheme.paths P) g o.val
    have bank := sib g o.val lim le ht rank bin o.property (cof o.val) G.gen G.tour live low
      (fun s _ => cost s)
    have sb := LinearBVASS.grow i b s
    have sk := LinearBVASS.grow i k (budget i b s)
    have rr := rw g o.val (ht.up sb) S.property.seeded bin live rank o.property (cof o.val) _ (trim_size bank)
    apply Width.up (finish (ht.up (Nat.le_trans sb sk)) rr le bin p)
    apply Nat.le_trans _ (subsequent (b+k+j) (Nat.le_refl s))
    apply Nat.le_trans (mono lim (Nat.le_refl _) (Nat.le_refl _))
    exact subsequent _ (subsequent _ (Nat.le_refl _))
theorem seeded_width (hd : 2 ≤ D)
    (base : FirstRank (clockPaths D) (seededSteps D))
    (jobs : SeededJobs (clockPaths D) (Executable.make (pathsWithClock D))) :
    ∃ k, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D-1) (budget (2*D-2) k s))
        ((seededEngine D D (Nat.le_refl _) T bin).form p) :=
  top_width (P := clockPaths D) (via_limit D) hd base
    (seeded_pass (via_limit D) hd (seeded_rays (via_limit D) jobs))

end AckermannBVASS.Joint.Effective.Geometric
