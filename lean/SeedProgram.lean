import SeedReverse
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Dimension Inventory LinearBVASS Siblings Marks Patterns Rank Restrict
variable {T : Table D d q} {L : List (Mark q d)}

def prefill (paths : Family.Paths D) (solve : Unary.Solver D (d+1)) (T : Table D (d+1) q)
    (bin : Binary (system T)) (g : Dimension.Strong T) (live : SideLeaves T)
    (cof : ∀ p, Cofinal (system T) p) (pair : ∃ p, Residue.side T p)
    (rank : Dimension.Bound T (r+1)) (low : Lower D (d+1) r) :
    {L // Seeds T L} := by
  let o := Dimension.pick solve T pair
  let G := supply T bin paths g o.val
  let N := network solve g o.val o.property (cof o.val) G.gen
  let A := rankedSiblings solve bin g o.property (cof o.val) rank low
    (fun p x e => ⟨p,x,live p x e,[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩)
    N G.tour (positive N) (boundary solve rank N G.tour bin G.gen live low)
  exact ⟨seedList solve A.trim,seed_list solve A.trim⟩

def seededBranches (P : Scheme.Nonzero D) (maker : Patterns.Make D) : Branches D := by
  intro d le solve fb r q T bin g live cof pair rank low
  let L := prefill (Scheme.paths P) solve T bin g live cof pair rank low
  let U := withLeaves T L.val
  have fork : ∃ p, Residue.side U p := pair.imp (fun _ x => (side_iff _).mpr x)
  let F := Patterns.rankedBranches (generate P) maker le solve fb r U (seed_binary bin _)
    (L.property.connected g) (L.property.live live) (L.property.high cof) fork (L.property.rank rank) low
  exact ⟨F.form,fun p x => (F.spec p x).trans (withLeaves_spec L.property.real)⟩

def seededSteps (D : Nat) : Branches D :=
  SideLayers.useOne (seededBranches (clockPaths D) (Executable.make (pathsWithClock D)))

def seededEngine (D d : Nat) (le : d ≤ D) : Reindex.Engine D d :=
  fun T bin => Preserve.engine (clockPaths D) (seededSteps D) d le d T bin (Dimension.ambient T)

def seededProgram (d : Nat) : Pipeline.Algorithms d where
  solve := Family.solver (pathsWithClock d)
  split := fun T bin => Reindex.completeSplit (seededEngine d d (Nat.le_refl _) T bin)

theorem seeded_correct (d : Nat) (w : List Bool) :
    Pipeline.run (seededProgram d) w = true ↔ Encoding.language (some d) w :=
  Pipeline.correct _ _

theorem seeded_bound_of_simulation (hd : 2 ≤ d) (sim : Simulation (seededProgram d)) :
    InFWithIteratedPadding (2*d-1) (Encoding.language (some d)) := reachability_bound_of_implementation hd sim.implementation

#guard !(Pipeline.run (seededProgram 2) [])
#guard !(Pipeline.run (seededProgram 2) (Encoding.codec.put (1,1,[],0,[0])))
end AckermannBVASS.Joint.Effective.Geometric
