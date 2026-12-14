import BoxInterior
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict

theorem ClosedAt.restrict {T : Table D d q} {P} (h : ClosedAt B T P)
    (s : Fin m → Fin q) (v : Fin m → Int) (a : Effect d) :
    ClosedAt B (Restrict.table s v a T) (fun i => P (s i)) := by
  intro t m w x f sz l e kids eq
  obtain ⟨is,_,g⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,k⟩ := List.mem_flatMap.mp g
  obtain ⟨row,b,rfl⟩ := List.mem_map.mp k
  change l.map Prod.fst = is at e
  subst is
  obtain ⟨u,z,⟨c,_⟩,_,rfl⟩ := f.join
  rw [show project (Fin.castAdd 0) (pack u z) = u from funext fun _ => pack_l ..] at eq
  apply h.label b c sz (l.map fun y => (s y.1,y.2))
  · simp [List.map_map,Function.comp_def]
  · intro y k
    obtain ⟨x,o,rfl⟩ := List.mem_map.mp k
    exact kids x o
  simpa only [List.map_map,Function.comp_def] using eq

theorem Safe.merge {P : Fin q → Vec d → Prop} {A : Sets D d (Restrict.tags q R).length}
    (h : Safe B (fun i => P (state q R i)) A) : Safe B P (Restrict.merge R A) := by
  intro p x t
  obtain ⟨i,m,f⟩ := t.union
  rw [← beq_iff_eq.mp (List.mem_filter.mp m).2]
  exact h i _ f

def WallSafe {T : Table D d q} {H : Fin m → Effect d}
    (A : Directions.Boundary T H) (s B : Nat) (P : Fin q → Vec d → Prop) :=
  ∀ {n} (sel : Fin (n+1) → Fin d) (cl : Closed H sel) no L, n+1 ≤ s → L ≤ s →
    Safe B P (A sel cl no L).form

theorem boundary_safe {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q r M} {T : Table D d q} (g : Strong T) (o : Fin q),
      TableSize s T → ∀ (rank : Bound T (r+1)) (bin : Rank.Binary (system T)),
      let H := (data T paths g o).H
      ∀ (side : Residue.side T o) (cof : Cofinal (system T) o) (gen : Dimension.Generated T H),
      let solve := Family.solver (d := d) paths
      let N := network solve g o side cof gen
      ∀ (tour : Directions.Tour N) (live : SideLeaves T) (lower : Lower D d r),
        let B := budget (max 2 D) k s
        DownSafe lower B M → ∀ {P}, ClosedAt M T P →
        WallSafe (boundary solve rank N tour bin gen live lower) s M P := by
  obtain ⟨i,f⟩ := state_plan h
  obtain ⟨j,u⟩ := separator_cost
  obtain ⟨k,w⟩ := range_cost h
  obtain ⟨l,y⟩ := restriction_elem
  refine ⟨i+j+k+l,?_⟩
  intro s d q r M T g o a rank bin H side cof gen solve N tour live lower B run P hP
    n sel cl no L _ le
  let X := budget (max 2 D) i s
  let Y := budget (max 2 D) j X
  let Z := budget (max 2 D) k Y
  have sx : s ≤ X := LinearBVASS.grow ..
  have xy : X ≤ Y := LinearBVASS.grow ..
  have yz : Y ≤ Z := LinearBVASS.grow ..
  have sy := Nat.le_trans sx xy
  have sz := Nat.le_trans sy yz
  let a₀ := Eliminate.find sel H cl no
  obtain ⟨_,count,abs,_⟩ := f g o o a
  have mag (i) : (a₀.val i).natAbs ≤ Y := Nat.le_trans
    (u cl no (Nat.le_trans a.dim sx) count abs i)
    (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  let R := rangeBound (routing solve N) solve a₀.val (Restrict.ceiling a₀.val L)
  have cap : R ≤ Z := w g o side cof gen (a.up sy) mag (Nat.le_trans le sy)
  have total : restrictionSize Z ≤ B := by
    unfold B budget; simp only [iterate_add]
    exact Nat.le_trans (y Z) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  have table := (restriction_table (a.up sz) (fun i => Nat.le_trans (mag i) yz) cap).up total
  have red := (Dimension.drop N tour a₀.property rank (state q R) (value q R)).2

  exact Safe.merge (run _ (Restrict.binary _ _ a₀.val T) red table (hP.restrict _ _ _))

end AckermannBVASS.ClockTM

