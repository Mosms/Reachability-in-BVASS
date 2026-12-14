import BoxSample
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}
variable {K : Fin m → Store.Key q n} {sel : Fin n → Fin d}
open Siblings Inventory
variable {b : Vec n} {out : Output sel T b}
open Tail Dimension

def DownSafe (low : Dimension.Lower D d rankN) (s B : Nat) :=
  ∀ {q} (T : Table D d q) (bin : Rank.Binary (system T)) (rank : Dimension.Bound T rankN),
    TableSize s T → ∀ {P}, ClosedAt B T P → Safe B P (low T bin rank).form

theorem DownSafe.down {low : Dimension.Lower D d rankN} (h : DownSafe low t B) (l : s ≤ t) :
    DownSafe low s B := fun T b r a => h T b r (a.up l)

theorem backed_interior (D : Nat) :
    ∃ k, ∀ {s d q n y} {T : Table D (d+1) q} (g : Dimension.Strong T) (o : Fin q)
      (bin : Rank.Binary (system T)), d ≤ D → TableSize s T → n ≤ s →
      let H := (data T (Scheme.paths (clockPaths D)) g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let N := Dimension.network (Family.solver (Scheme.paths (clockPaths D))) g o side cof gen
      ∀ (tour : Directions.Tour N) (pos : Pump.Positive H)
        (sel : Fin n → Fin (d+1)) {x}, Directions.choose sel H = some x →
        let solve := Family.solver (d := d+1) (Scheme.paths (clockPaths D))
        let b := project sel (Directions.demand solve N tour pos)
        let S := Cosets.charts sel H N.base
        ∀ (f : ∀ v ∈ Siblings.periods S, Output (fun i => sel ((zerosOf v).get i)) T
            (project (zerosOf v).get b)),
        let L := childrenFor (sel := sel) (b := b) S f
        ∀ (rank : Dimension.Bound T (y+1)) (lower : Dimension.Lower D (d+1) y) (j : Fin n)
          (r : Siblings.Ready sel T b H N.base (past solve L) (inherited solve L))
          (cone : Cone sel T b H (Directions.vector H x)),
        let out := rankedInterior solve g side cof rank lower j (saved solve L) r cone bin
        (∀ v h, FitsOutput solve s (f v h)) →
        ∀ {B P}, ClosedAt B T P → (∀ c ∈ L, Backed B P solve c.data) →
        DownSafe lower (budget (max 2 D) k s) B →
        Shield D (budget (max 2 D) k s) B → Backed B P solve out := by
  obtain ⟨i,u⟩ := children_cost (via_limit D)
  obtain ⟨j,v⟩ := combine_cost (via_limit D)
  obtain ⟨p,c⟩ := store_elem
  obtain ⟨l,y⟩ := backed_sample D
  refine ⟨i+j+p+l,?_⟩
  intro s d q n y₀ T g o bin le a ns H side cof gen N tour pos sel x chosen solve b S f L
    rank lower idx r cone out ok B P cl kids low sh
  obtain ⟨_,hist,len,sm,le'⟩ := u g o bin a ns side cof gen tour pos sel f ok
  obtain ⟨_,_,short,lim⟩ := v g o bin a ns side cof gen tour pos sel chosen f
    (clockedEngine D d le) idx r cone ok
  let I := max 2 D
  let U := budget I (i+j) s
  have su : s ≤ U := LinearBVASS.grow ..
  have iu : budget (max 2 D) i s ≤ U := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have ju : budget (max 2 D) j s ≤ U := mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)
  obtain ⟨hs,ls⟩ := Backed.history kids
  let R := Siblings.bound solve sel T b H N.base (inherited solve L)
  let E := previous (past solve L)
  let test := Store.filterAt solve sel T b R E (Cosets.eligible sel H N.base)
    (clearAt (past solve L)) (inherited solve L)
  have wt : ∀ z, Width U (E z) := fun z => (hist z).up iu
  have nt := Nat.le_trans ns su
  have rl : R ≤ U := Nat.le_trans le' iu
  have table := compiled_size (a.up su) sel nt test rl wt
  have big := Nat.le_trans (c U) (Nat.le_trans
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)) (subsequent p (Nat.le_refl U)))
  refine y (out := out) (a.up su) nt rl wt (Nat.le_trans len iu) (fun _ m => Nat.le_trans (sm _ m) iu) rfl
    (short.up ju) (fun _ m => Nat.le_trans (lim _ m) ju) cl hs ls ?_
    (sh.down (subsequent l (Nat.le_trans (LinearBVASS.grow I p U) (subsequent p (Nat.le_refl U)))))
  have drop : Dimension.Bound (Store.compiled R test sel T E) y₀ :=
    (Dimension.stored sel idx g side cof (Store.allowed q n R test)
      (fun p z e => ((interior_input solve r cone).safe p z e).1) rank).2
  exact hs.answer (low _ (Store.binary _ _ _ _) drop
    (table.up (Nat.le_trans big (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))))
    (cl.store hs))

end AckermannBVASS.ClockTM
