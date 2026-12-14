import BoxPaths
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Siblings
variable {V : OrdinaryVASS d} {p q : Fin V.states} {y : Vec d}

open Arity Encoding Rank
theorem padding_absorbed_by_bvass_time (hd : 2 ≤ D) (a b n : Nat) :
    budget (2*D-2) b (bvassTime D a n) ≤ bvassTime D (a+b) n := by
  unfold bvassTime
  rw [show 2*D-1 = 2*D-2+1 by omega]
  unfold budget; rw [iterate_add (F _) a b]
  exact afterTop ..

theorem root_formula_cut_iff_reach (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ l, ∀ {s q} {T : Table D D q} (bin : Binary (system T)), TableSize s T →
      ∀ p (x : Vec D), norm x ≤ s →
        (Cut (bvassTime D l s) (bvassTime D l s) ((rootFormulas ok T bin).form p) x ↔
          Reach (system T) p x) := by
  obtain ⟨i,r⟩ := root_formula_width hd ok
  obtain ⟨j,h⟩ := formula_cut_of_sat hd
  refine ⟨i+j,?_⟩
  intro s q T bin a p x l
  rw [← (rootFormulas ok T bin).spec]
  have b : s ≤ bvassTime D i s := by simpa [budget] using elementary_budget_le_bvass_time hd s 0 i
  have g := Nat.le_trans a.dim b
  exact ⟨Cut.sound,fun hit => (h (r bin a p) g g (Nat.le_trans l b) hit).up
    (padding_absorbed_by_bvass_time hd i j s) (padding_absorbed_by_bvass_time hd i j s)⟩

def rootForm (ok : ScaleOK D k) (S : PlainSystem Nat D) (p : Nat) :=
  (rootFormulas ok (Arity.prepare D S p) (prepare_binary D S p)).form
    (Arity.number (support (splitRules S) (.inl p)) (.inl p))

theorem decoded_root_formula_cut_iff_reach (hd : 2 ≤ D) (ok : ScaleOK D k) :
    ∃ l, ∀ w r, decode w = some r → ∀ h : r.2.1 = D, ∀ S p x, system? r = some S →
      target? r = some (p,x) →
      (Cut (bvassTime D l w.length) (bvassTime D l w.length) (rootForm ok (h ▸ S) p) (h ▸ x) ↔
        Reach S.labelled p x) := by
  obtain ⟨i,g⟩ := decoded_table
  obtain ⟨j,f⟩ := root_formula_cut_iff_reach hd ok
  refine ⟨i+j,?_⟩
  intro w r e h S p x t u
  subst D
  obtain ⟨a,b⟩ := g S p x e t u
  have lev : bvassTime r.2.1 j (budget 2 i w.length) ≤ bvassTime r.2.1 (i+j) w.length := by
    apply F_arg_mono
    unfold budget; rw [iterate_add _ i j]
    exact mono (Nat.le_refl _) (Nat.le_refl _) (mono (by omega) (Nat.le_refl _) (Nat.le_refl _))
  have spec : (rootForm ok S p).atVec x ↔ Reach S.labelled p x :=
    (Reindex.Full.spec ..).trans (prepare_iff ..)
  refine ⟨fun z => spec.mp z.sound,fun z => ?_⟩
  exact ((f (prepare_binary _ _ _) a _ x b).mpr ((prepare_iff ..).mpr z)).up lev lev

end AckermannBVASS.ClockTM
