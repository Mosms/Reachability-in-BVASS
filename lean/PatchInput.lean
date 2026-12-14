import PatchBasis
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory Scheme Charts Eliminate Invariant
variable {H : Fin m → Effect d}

structure DualSize (s : Nat) (H : Fin m → Effect d) : Prop where
  len : (DualBasis.rows H).length ≤ s
  row : ∀ h ∈ DualBasis.rows H, ∀ i, (h.val i).natAbs ≤ s

theorem dual_size : ∃ k, ∀ {s m d} {H : Fin m → Effect d}, d ≤ s → m ≤ s →
    (∀ i j, (H i j).natAbs ≤ s) → DualSize (budget 2 k s) H := by
  obtain ⟨i,g⟩ := QE.arithmetic_bound
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id (fun s => s*2+s*4+6+(s+s)+(s*2+1+s+s+1)+1) := by elem_nat
  obtain ⟨k,b⟩ := y
  refine ⟨k+i,?_⟩
  intro s m d H ds ms small
  have lim : d*2+m*4+6+(s+s)+(m*2+1+s+s+1)+1 ≤ budget 2 k s :=
    Nat.le_trans (by width_mono) (b s)
  have h := (DualBasis.system_size small).up lim
  obtain ⟨_,len,ok⟩ := g (DualBasis.system H) (by omega) h.1 h.2
  unfold budget; rw [iterate_add]
  constructor
  · rw [DualBasis.rows,List.length_map,List.length_attach]
    unfold minima
    apply Nat.le_trans (List.length_filter_le ..)
    rw [List.length_map]; exact len
  intro z mem j
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp mem
  have ha := a.property
  unfold minima at ha
  dsimp only at ha
  obtain ⟨c,hc,hz⟩ := List.mem_map.mp (List.mem_filter.mp ha).1
  have u := (ok c hc).2.1
  change (DualBasis.row m a.val j).natAbs ≤ _
  rw [← hz]
  have l₁ := u ((j.castAdd d).castAdd m)
  have l₂ := u ((j.natAdd d).castAdd m)
  simp only [DualBasis.row,Eliminate.signed,budget] at *
  omega

def patchSize (s : Nat) := s*2+1+(s+s*s+s*s+1)

theorem equations_size {a : Effect d} (ds : d ≤ s) (ms : m ≤ s)
    (h : ∀ i j, (H i j).natAbs ≤ s) (b : ∀ i, (a i).natAbs ≤ s) :
    Sized (patchSize s) (Cosets.equations id H a).formula := by
  rw [EquationSystem.formula,Cosets.equations,List.map_map]
  constructor
  · apply Nat.le_trans (list_nodes _ _ (k := 1) (fun _ _ => Nat.le_refl _))
    rw [List.length_finRange]; unfold patchSize; omega
  apply allOk
  intro j _
  change SmallTerm _ (Cosets.row id H a j)
  have aux (f : Fin m → Fin (d+(m+m))) (i) :=
    Small.rename_bound (fun l => H l j) f (fun l => h l j) i
  have lim := Nat.mul_le_mul_right s ms
  constructor
  · have := b j
    simp [Cosets.row,AffineTerm.add,AffineTerm.scale,coord]
    unfold patchSize; omega
  intro i
  simp only [Cosets.row,AffineTerm.add,AffineTerm.scale,coord,Int.neg_one_mul,id_eq]
  apply Nat.le_trans (Int.natAbs_add_le ..)
  rw [Int.natAbs_neg]
  have unit : (coordinateRow (j.castAdd (m+m)) i).natAbs ≤ 1 := by
    unfold coordinateRow; split <;> decide
  apply Nat.le_trans (Nat.add_le_add (Nat.le_trans (Int.natAbs_add_le ..) ?_) unit)
  · change m*s+m*s+1 ≤ patchSize s; unfold patchSize; omega
  rw [Int.natAbs_neg]
  exact Nat.add_le_add (aux ..) (aux ..)
end AckermannBVASS.Joint.Effective.Geometric
