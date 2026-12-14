import WaveWitness
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension LinearBVASS Scheme
variable {T : Table D d q} {A : Sets D d q} {W K M : Nat}


def RootSample (T : Table D d q) (s H : Nat) :=
  ∀ (i : Fin d) (p : Fin q) (M : Nat), 0 < M → M ≤ s → ∀ b x : Vec d, norm b ≤ s →
    Reach (system T) p x → dominates x b →
    ∃ y, (Height.roots T H p).atVec y ∧ dominates y b ∧ norm y ≤ H ∧
      (y i : Int) % M = (x i : Int) % M

theorem root_sample (paths : Family.Paths D) (h : PathLimit paths) :
    ∃ k, ∀ {s d q} {T : Table D d q}, TableSize s T → Binary (system T) →
      RootSample T s (budget (max 2 D) k s) := by
  have id' : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨a,f⟩ := Inventory.restriction_elem
  obtain ⟨c,u⟩ := id'.plus max_height
  obtain ⟨e,g⟩ := id'.plus max_width
  obtain ⟨l,sm⟩ := small_demand h
  let R := max 2 D
  refine ⟨a+c+e+l,?_⟩
  intro s d q T ht bin i p M pos ms b x bs hx ok
  let U := Modular.tagged M T i p pos
  let r := Modular.code M i p x pos
  let A := budget R a s
  let C := budget R (a+c) s
  let E := budget R (a+c+e) s
  let H := budget R (a+c+e+l) s
  have sa : s ≤ A := LinearBVASS.grow ..
  have ac : A ≤ C := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have ce : C ≤ E := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have eh : E ≤ H := mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)
  have sz : TableSize A U := (Inventory.modular_table ht i p pos ms).up
    (Nat.le_trans (f s) (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  have depth : Height.bound U b ≤ C := by
    unfold C budget; rw [iterate_add]
    exact Nat.le_trans (bound_size sz b (Nat.le_trans bs sa))
      (Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (u A)
        (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _))))
  have width : Width E (Height.roots U (Height.bound U b) r) := by
    apply (roots_size (sz.up ac) depth r).up
    unfold E budget; rw [iterate_add]
    exact Nat.le_trans (Nat.le_add_left ..) (Nat.le_trans (g C)
      (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
  have cov : Height.cover (Family.solver paths) U r b = true :=
    (Height.cover_spec ..).mpr ⟨x,Modular.lift M T i p pos bin hx,ok⟩
  rw [Height.cover,Height.witness_spec,Height.above_spec] at cov
  obtain ⟨w,hw,dom⟩ := cov
  have se := Nat.le_trans sa (Nat.le_trans ac ce)
  obtain ⟨y,hy,dy,lim⟩ := sm (Nat.le_trans ht.ambient se) (Nat.le_trans ht.dim se)
    width (Nat.le_trans bs se) hw dom
  obtain ⟨t,rt,valid,len⟩ := (Height.roots_spec ..).mp hy
  have run : Reach (system U) r y := ⟨t,rt,valid⟩
  have residue := (Modular.back _ _ _ _ _ run).2
  unfold r at residue
  rw [Eliminate.dot_unit,Int.one_mul,Modular.read_code] at residue
  refine ⟨y,(Height.roots_spec ..).mpr ?_,dy,?_,?_⟩
  · refine ⟨Paint.erase (fun j => (Modular.read M p pos j).1) t,?_,
      erase_tag _ _ _ _ valid,Nat.le_trans (Paint.height ..)
        (Nat.le_trans len (Nat.le_trans depth (Nat.le_trans ce eh)))⟩
    simp only [Paint.root,rt,r,Modular.read_code]
  · unfold budget; rw [iterate_add (F _) (a+c+e)]; exact lim
  simpa [intVec,← Int.natCast_emod] using residue



def LabelSample (D d s H : Nat) :=
  ∀ (G : Form D d), Width s G → ∀ (i : Fin d) (M : Nat), 0 < M → M ≤ s →
    ∀ b x : Vec d, norm b ≤ s → G.atVec x → dominates x b →
    ∃ y, G.atVec y ∧ dominates y b ∧ norm y ≤ H ∧
      (y i : Int) % M = (x i : Int) % M

theorem label_sample (paths : Family.Paths D) (h : PathLimit paths) :
    ∃ k, ∀ {s d}, D ≤ s → d ≤ s → LabelSample D d s (budget (max 2 D) k s) := by
  obtain ⟨a,f⟩ := Inventory.restriction_elem
  obtain ⟨l,g⟩ := small_demand h
  refine ⟨a+l,?_⟩
  intro s d ds dim G w i M pos ms b x bs hx dom
  let B := budget (max 2 D) a s
  have sb : s ≤ B := LinearBVASS.grow ..
  let z : Int := (x i : Int) % M
  have mz : z.natAbs ≤ s+2*s+s*(s*s) := by
    have nn := Int.emod_nonneg (x i : Int) (by omega : (M : Int) ≠ 0)
    have lt := Int.emod_lt_of_pos (x i : Int) (by omega : (0 : Int) < M)
    unfold z; omega
  have wd : Width B (Modular.cut M (unitCoeff i 1) z G) := by
    apply (Inventory.modular_cut ms w dim ds _ mz).up
    · apply Nat.le_trans _ (Nat.le_trans (f s)
        (mono (Nat.le_max_left ..) (Nat.le_refl _) (Nat.le_refl _)))
      unfold Inventory.restrictionSize; omega
    intro j; unfold unitCoeff; split <;> simp <;> omega
  have ok := (Modular.cut_spec M (unitCoeff i 1) z G x).mpr
    ⟨hx,by simp [Eliminate.dot_unit,z,intVec]⟩
  obtain ⟨y,hy,dy,lim⟩ := g (Nat.le_trans ds sb) (Nat.le_trans dim sb) wd
    (Nat.le_trans bs sb) ok dom
  obtain ⟨m,eq⟩ := (Modular.cut_spec ..).mp hy
  unfold budget; rw [iterate_add]
  exact ⟨y,m,dy,lim,by simpa [Eliminate.dot_unit,intVec,z] using eq⟩

end AckermannBVASS.Joint.Effective.Geometric
