import ModularSize
namespace AckermannBVASS.SideLayers
open Rows Rank Residue Dimension Relations Siblings LinearBVASS Joint.Effective.Geometric

theorem representatives_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q M} {T : Table D d q} (i : Fin d) (p : Fin q) (pos : 0 < M),
      TableSize s T → M ≤ s →
      ∀ z ∈ Modular.representatives M T i (Family.solver paths) p pos,
        norm z ≤ budget (max 2 D) k s := by
  obtain ⟨i,f⟩ := Inventory.restriction_elem
  obtain ⟨j,g⟩ := bounded_size
  have x : Elementary id (fun x : Nat => x) := initial fun _ => Nat.le_refl _
  obtain ⟨k,b⟩ := (LinearBVASS.fixed 2).power x
  obtain ⟨l,u⟩ := witness_cost h
  refine ⟨i+j+k+l,?_⟩
  intro s d q M T r p pos a le z m
  obtain ⟨v,_,eq⟩ := List.mem_filterMap.mp m
  have t := (Inventory.modular_table a r p pos le).up (f s)
  have w := g t (Arity.number (Modular.index q M) (p,v))
  apply Nat.le_trans (u w.size eq)
  unfold budget; rw [iterate_add]
  apply LinearBVASS.mono (Nat.le_refl _) (Nat.le_refl _)
  apply Nat.le_trans (b _)
  rw [iterate_add (F (max 2 D)) (i+j),iterate_add (F (max 2 D)) i]
  apply LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _)
  exact LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _)
    (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))

theorem ray_width (D : Nat) (a : D ≤ s) (l : d ≤ s) (pos : 0 < s)
    {b c : Vec d} (h : norm b ≤ s) (g : norm c ≤ s) :
    Width (s*2+1+s+1+s) (ray D b c) := by
  have t : Joint.FitsInput [] [c] s :=
    ⟨by simp,pos,by simpa using g⟩
  refine ⟨Nat.pow_pos (by decide),?_⟩
  intro z m
  obtain rfl := List.mem_singleton.mp m
  exact ⟨fun _ e => False.elim (List.not_mem_nil e),Nat.zero_le _,show d ≤ _ by omega,by omega,
    (inChart_size (L := (b,[c])) t h).up (by omega)⟩

def raySize (s : Nat) := s*s+(s+(s*2+1+s+1+s))

theorem bank_cost {paths : Family.Paths D} (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q} (i : Fin d) (g : Strong T)
      (rank : Bound T 1) (bin : Binary (system T)) (cof : ∀ p, Cofinal (system T) p)
      (p : Fin q), TableSize s T →
      let A := bank (Family.solver paths) i g rank bin cof p
      let R := budget (max 2 D) k s
      A.bound ≤ R ∧ Width R A.form := by
  obtain ⟨i,f⟩ := pump_cost h
  obtain ⟨j,v⟩ := representatives_cost h
  have x : Elementary id (fun x : Nat => x) := initial fun _ => Nat.le_refl _
  have y : Elementary id raySize := by unfold raySize; elem_nat
  obtain ⟨k,c⟩ := y
  refine ⟨i+j+k,?_⟩
  intro s d q T t g rank bin cof p a A R
  let B := budget (max 2 D) i s
  let U := budget (max 2 D) j B
  have sb : s ≤ B := LinearBVASS.grow ..
  have bu : B ≤ U := LinearBVASS.grow ..
  have su := Nat.le_trans sb bu
  have lim : raySize U ≤ R := by
    unfold R budget; rw [iterate_add,iterate_add]
    exact Nat.le_trans (c U) (LinearBVASS.mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))
  unfold A bank
  split
  · rename_i test
    have side := (Active.test_spec ..).mp test
    let P := pump (Family.solver paths) g side (cof p)
    have pb : norm P.c ≤ B := f g side (cof p) a
    have pt := Nat.le_trans (norm_covers P.c t) pb
    let L := Modular.representatives (P.c t) T t (Family.solver paths) p (P.pos t)
    have len : L.length ≤ U := by
      apply Nat.le_trans (List.length_filterMap_le ..)
      rw [List.length_finRange]; exact Nat.le_trans pt bu
    have small (z) (m : z ∈ L) : norm z ≤ U := v t p (P.pos t) (a.up sb) pt z m
    have pos := P.pos t
    refine ⟨Nat.le_trans (Joint.PlaneRank.sum_map L norm small)
      (Nat.le_trans (Nat.mul_le_mul_right _ len) (by unfold raySize at lim; omega)),?_⟩
    exact (Width.union L (fun z => ray D z P.c) (fun z m =>
      ray_width D (Nat.le_trans a.ambient su) (Nat.le_trans a.dim su) (by omega)
        (small z m) (Nat.le_trans pb bu))).up (by unfold raySize at lim; omega)
  exact ⟨Nat.zero_le _, (Width.union ([] : List Nat) (fun _ => Form.trivial D d)
    (s := R) (by simp)).up (by simp)⟩
end AckermannBVASS.SideLayers
