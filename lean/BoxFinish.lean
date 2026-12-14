import BoxShield
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}

open Rank Scheme
theorem finish_safe (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q B} {T : Table D d q} {data : Pipeline.Split T},
      TableSize s T → CatalogueSize s data → ∀ (le : d ≤ D) (bin : Binary (system T)) {P},
      ClosedAt B T P → Safe B P data.free → Shield D (budget D k s) B →
      Safe B P ((Reindex.finish (Family.solver (Scheme.paths (clockPaths D))) le T bin data).form) := by
  have h := via_limit D
  have x : Elementary id (fun s : Nat => s) := LinearBVASS.initial fun _ => Nat.le_refl _
  obtain ⟨a,f⟩ := (LinearBVASS.fixed 2).power x
  obtain ⟨b,g⟩ := form_cost h
  obtain ⟨c,e⟩ := (x.times x |>.plus x).plus (x.times (LinearBVASS.fixed 2))
  obtain ⟨k,w⟩ := compile_safe hd
  refine ⟨a+b+c+k,?_⟩
  intro s d q B T data ht ds le bin P cl safe sh
  rw [Nat.max_eq_right hd] at g
  let i := D
  let U := budget i (a+b) s
  let V := budget i (a+b+c) s
  let solve := Family.solver (d := d) (Scheme.paths (clockPaths D))
  let L := mix solve (system T) data.free data.extra
  have su : s ≤ U := LinearBVASS.grow ..
  have sv : s ≤ V := LinearBVASS.grow ..
  have uv : U*U+U+U*2 ≤ V := Nat.le_trans (e U)
    (Nat.le_trans (mono hd (Nat.le_refl _) (Nat.le_refl _))
      (subsequent _ (Nat.le_refl U)))
  have good : ∀ z, Good U (Family.formula (Scheme.paths (clockPaths D)) (data.free z)) := by
    intro z
    apply (g _ (ds.free z).size).up
    exact subsequent _ (Nat.le_trans (f s) (mono hd (Nat.le_refl _) (Nat.le_refl _)))
  have len : L.length ≤ V := by
    unfold L mix freeList
    rw [List.length_append,List.length_map]
    apply Nat.le_trans (Nat.add_le_add (PlaneRank.flat_bound _ _ (n := U) ?_) ds.count)
    · rw [List.length_finRange]
      have := Nat.mul_le_mul (Nat.le_trans ht.states su) (Nat.le_refl U)
      omega
    intro z
    rw [List.length_map]
    change ((Family.formula (Scheme.paths (clockPaths D)) (data.free z)).colours.map _).length ≤ _
    rw [List.length_map]
    exact (good z).1
  have fields : ∀ j, norm (L.get j).base ≤ V ∧ (L.get j).modulus ≤ V := by
    intro j
    have mem := List.get_mem L j
    generalize L.get j = y at mem ⊢
    rcases List.mem_append.mp mem with m | m
    · obtain ⟨z,_,mz⟩ := List.mem_flatMap.mp m
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mz
      obtain ⟨r,mr,rfl⟩ := List.mem_map.mp mt
      have o := (good z).2 r mr
      exact ⟨Nat.le_trans o.2.1 (by omega),Nat.le_trans (Nat.mul_le_mul_right 2 o.1) (by omega)⟩
    obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
    exact ⟨Nat.le_trans (ds.fields _ mr).1 sv,Nat.le_trans (ds.fields _ mr).2 sv⟩

  exact w (C := L.get) (ht.up sv) (fun z => (ds.free z).up sv) len (fun j => (fields j).1)
    le cl safe (fun _ _ => Iff.rfl) (sh.down (subsequent k (Nat.le_refl V)))

theorem levels_safe (hd : 2 ≤ D) :
    ∃ k, ∀ {s d q B} {T : Table D d q}, TableSize s T → ∀ (le : d ≤ D) {n}, n ≤ 1 →
      ∀ {P}, ClosedAt B T P → Shield D (budget D k s) B →
      Safe B P (Strata.levels T (Family.solver (Scheme.paths (clockPaths D))) le n) := by
  obtain ⟨i,g⟩ := first_width (via_limit D)
  rw [Nat.max_eq_right hd] at g
  obtain ⟨j,f⟩ := extension_elem
  refine ⟨i+j,?_⟩
  intro s d q B T a le n l P h sh
  have t : s ≤ budget D i s := LinearBVASS.grow ..
  have u : s ≤ extensionSize (budget D i s) := by unfold extensionSize; omega
  have ext := sh.down (subsequent j (Nat.le_refl (budget D i s)))
  have big := ext.down (Nat.le_trans (f (budget D i s)) (mono hd (Nat.le_refl _) (Nat.le_refl _)))
  have empty : Safe B P (Strata.empty D d q) := by
    intro p x m; obtain ⟨_,u,_⟩ := Cut.union m; contradiction
  have init := h.first empty ((big.down u).ready (table_rows a).1 a.dim) le
  cases n with
  | zero => exact init
  | succ n =>
    obtain rfl : n = 0 := by omega
    exact h.next init (big.ready (extension_size (a.up t) (g a le)) (Nat.le_trans a.dim u)) le

end AckermannBVASS.ClockTM

