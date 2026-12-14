import BoxPrefill
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

theorem seeded_safe (hd : 2 ≤ D) (le : d+1 ≤ D) (fb : Reindex.Engine D d)
    (low : Lower D (d+1) r) (hr : 1 ≤ r) (di : max 2 D ≤ i)
    (ctrl : WidthAtLevel i low) (protect : BoxSafetyAtLevel i low) :
    ∃ k, ∀ {s B}, Shield D (budget i k s) B →
      BranchSafe (applied (seededSteps D le (Family.solver (via D)) fb r) low) s B := by
  obtain ⟨k,rw⟩ := seeded_rays (via_limit D) (high_rank D) le low hr di ctrl
  obtain ⟨v,prep⟩ := prefill_size (via_limit D) di le ctrl
  obtain ⟨v',init⟩ := prefill_safe D di le ctrl
  obtain ⟨j,finish⟩ := catalogue_safe hd
  obtain ⟨a,cost⟩ := ctrl
  obtain ⟨b,sib⟩ := ranked_budget (via_limit D) a
  obtain ⟨b',back⟩ := ranked_safe D a
  obtain ⟨c,job⟩ := high_rank D
  obtain ⟨e,wall⟩ := wall_safe (via_limit D)
  obtain ⟨f,down⟩ := protect
  let z := v+v'+b+b'+k+j+c+e
  refine ⟨z+f,?_⟩
  cases r with
  | zero => omega
  | succ r =>
    intro n B sh q V bv gv lv cv pv rv hv P hP
    let R := budget i z n
    have lo : DownSafe low R B := down (sh.down (subsequent f (Nat.le_refl R)))
    have shR : Shield D R B := sh.down (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _))
    have cap (m) (l : m ≤ z) : budget i m n ≤ R := mono (Nat.le_refl _) l (Nat.le_refl _)
    let s := budget i v n
    let S := prefill (via D) (Family.solver (via D)) V bv gv lv cv pv rv low
    let T := withLeaves V S.val
    have bin := seed_binary bv S.val
    have g := S.property.connected gv
    have live := S.property.live lv
    have cof := S.property.high cv
    have pair : ∃ p, Residue.side T p := pv.imp (fun _ x => (side_iff _).mpr x)
    have rank := S.property.rank rv
    have ht := prep bv gv lv cv pv rv hv
    have he := cap v' (by unfold z; omega)
    have cl : ClosedAt B T P := hP.leaves (init bv gv lv cv pv rv hv hP (lo.down he) (shR.down he))
    let solve := Family.solver (d := d+1) (via D)
    let o := Dimension.pick solve T pair
    let G := supply T bin (via D) g o.val
    have bank := sib g o.val di le ht rank bin o.property (cof o.val) G.gen G.tour live low
      (fun s _ => cost s)
    have hbb : budget i b' s ≤ R :=
      Nat.le_trans (subsequent _ (Nat.le_refl s)) (cap _ (by unfold z; omega))
    have backed := back g o.val di le ht rank bin o.property (cof o.val) G.gen G.tour live low
      (fun s _ => cost s) cl (lo.down hbb) (shR.down hbb)
    have sb := LinearBVASS.grow i b s
    have sk := LinearBVASS.grow i k (budget i b s)
    have rr := rw g o.val (ht.up sb) S.property.seeded bin live rank o.property (cof o.val) _ (trim_size bank)
    have jl := job le g o.val (ht.up sb) S.property.seeded bin live rank o.property (cof o.val) _ (trim_size bank)
    have eu : budget (max 2 D) e (budget (max 2 D) c (budget i b s)) ≤ R := by
      apply Nat.le_trans _ (cap (v+b+c+e) (by unfold z; omega))
      apply Nat.le_trans (mono di (Nat.le_refl _) (Nat.le_refl _))
      apply subsequent
      apply Nat.le_trans (mono di (Nat.le_refl _) (Nat.le_refl _))
      exact subsequent _ (subsequent _ (Nat.le_refl _))
    have ls := LinearBVASS.grow (max 2 D) c (budget i b s)
    have wallsOk := wall g o.val o.property (cof o.val) G.gen (ht.up (Nat.le_trans sb ls))
      bin live rank G.tour low (lo.down eu) cl
    have fu : budget D j (budget i k (budget i b s)) ≤ R := by
      apply Nat.le_trans _ (cap (v+b+k+j) (by unfold z; omega))
      apply Nat.le_trans (mono (Nat.le_trans (Nat.le_max_right ..) di) (Nat.le_refl _) (Nat.le_refl _))
      exact subsequent _ (subsequent _ (subsequent _ (Nat.le_refl _)))
    refine finish (ht.up (Nat.le_trans sb sk)) rr le bin cl ?_ (shR.down fu)
    intro p x m
    obtain ⟨y,l,t⟩ := Cut.union m
    rcases List.mem_cons.mp l with rfl|l
    · exact backed.failure _ _ t
    obtain rfl := List.mem_singleton.mp l
    obtain ⟨y,a,h⟩ := Cut.union t
    exact wallsOk y (jl.wall _ a) p x h

end AckermannBVASS.ClockTM

