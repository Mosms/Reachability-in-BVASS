import JobWidth
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q}

def JobsBound (P : Scheme.Nonzero D) (maker : Patterns.Make D) :=
  ∃ k, ∀ {s d q r} (le : d+1 ≤ D) {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q),
      TableSize s T →
      let paths : Family.Paths D := Scheme.paths P
      let solve := Family.solver (d := d+1) paths
      ∀ (bin : Binary (system T)) (live : Restrict.SideLeaves T)
        (rank : Dimension.Bound T (r+1)) (side : Residue.side T o) (cof : Cofinal (system T) o),
      let G := supply T bin paths g o
      let N := network solve g o side cof G.gen
      let C : Dimension.Core T r G.H := ⟨bin,live,rank,N,G.tour,G.gen⟩
      ∀ (A : Output id T (need C solve)), MarkSize s A →
        JobsSize (C := C) (solve := solve) (budget (max 2 D) k s) A (maker le solve C)


theorem rays_bound {P : Scheme.Nonzero D} (h : PathLimit (Scheme.paths P))
    {maker : Patterns.Make D} (jobs : JobsBound P maker) : RayBound P maker := by
  obtain ⟨b,f⟩ := jobs
  obtain ⟨c,w⟩ := wall_width h
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s*s+s+(2+(s+(s+s)))) := by elem_nat
  obtain ⟨e,final⟩ := y
  intro d i r le lower _ lim ctrl
  obtain ⟨a,u⟩ := ctrl
  refine ⟨b+c+a+e,?_⟩
  intro s q T g o ht paths solve bin live rank side cof G N C A ma
  let X := budget (max 2 D) b s
  let Y := budget (max 2 D) c X
  let Z := budget i a Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have ready := f le g o ht bin live rank side cof A ma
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

def clockPaths (D : Nat) : Scheme.Nonzero D :=
  fun P L g h => pathsWithClock D P L g (fun t m => (h t m).1)

def clockBranches (D : Nat) : Branches D :=
  SideLayers.useOne (Patterns.rankedBranches (generate (clockPaths D))
    (Executable.make (pathsWithClock D)))

theorem preserved_width (hd : 2 ≤ D)
    (base : FirstRank (clockPaths D) (clockBranches D))
    (jobs : JobsBound (clockPaths D) (Executable.make (pathsWithClock D))) :
    ∃ k, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p, Width (F (2*D-1) (budget (2*D-2) k s))
        ((preservedEngine D D (Nat.le_refl _) T bin).form p) :=
  top_width (P := clockPaths D) (via_limit D) hd base
    (preserves_width (via_limit D) hd (rays_bound (via_limit D) jobs))
end AckermannBVASS.Joint.Effective.Geometric
