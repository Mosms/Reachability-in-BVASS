import BoxRanked
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank
abbrev via (D : Nat) : Family.Paths D := Scheme.paths (clockPaths D)

theorem Backed.trimmed {T : Table D d q} {P B} {b : Vec d}
    {solve : Unary.Solver D d} {A : Output id T b} (h : Backed B P solve A) :
    Listed P (seedList solve A.trim) := by
  intro u m
  have k : u ∈ minimal A.marks := (List.mem_filter.mp m).1
  obtain ⟨x,e,l⟩ := (A.lifts_spec solve u.1 u.2).mpr ((A.minima _ _).mp k)
  have y : x = u.2 := l
  rw [← y]
  exact h.reps _ e

theorem prefill_safe (D : Nat)
    {low : Lower D (d+1) r} (di : max 2 D ≤ i) (le : d+1 ≤ D) (ctrl : WidthAtLevel i low) :
    ∃ k, ∀ {s q} {T : Table D (d+1) q} (bin : Binary (system T)) (g : Dimension.Strong T)
      (live : SideLeaves T) (cof : ∀ p, Cofinal (system T) p) (pair : ∃ p, Residue.side T p)
      (rank : Dimension.Bound T (r+1)), TableSize s T →
      ∀ {B P}, ClosedAt B T P → DownSafe low (budget i k s) B → Shield D (budget i k s) B →
      Listed P (prefill (via D) (Family.solver (via D)) T bin g live cof pair rank low).val := by
  obtain ⟨a,u⟩ := ctrl
  obtain ⟨b,w⟩ := ranked_safe D a
  refine ⟨b,?_⟩
  intro s q T bin g live cof pair rank ht B P h lo sh
  let solve := Family.solver (d := d+1) (via D)
  let o := Dimension.pick solve T pair
  let G := supply T bin (via D) g o.val
  exact (w g o.val di le ht rank bin o.property (cof o.val) G.gen G.tour live low
    (fun s _ => u s) h lo sh).trimmed

def BranchSafe (branch : BranchAt D d r) (s B : Nat) :=
  ∀ {q} (T : Table D (d+1) q) (bin : Rank.Binary (system T))
    (g : Dimension.Strong T) (live : Restrict.SideLeaves T)
    (cof : ∀ p, Cofinal (system T) p) (pair : ∃ p, Residue.side T p)
    (rank : Bound T r), TableSize s T →
    ∀ {P}, ClosedAt B T P → Safe B P ((branch T bin g live cof pair rank).form)

def BoxSafetyAtLevel (i : Nat) (low : Lower D d r) :=
  ∃ k, ∀ {s B}, Shield D (budget i k s) B → DownSafe low s B

theorem BoxSafetyAtLevel.up {low : Lower D d r} (h : BoxSafetyAtLevel i low) (l : i ≤ j) : BoxSafetyAtLevel j low := by
  obtain ⟨k,g⟩ := h
  exact ⟨k,fun sh => g (sh.down (mono l (Nat.le_refl _) (Nat.le_refl _)))⟩

end AckermannBVASS.ClockTM

