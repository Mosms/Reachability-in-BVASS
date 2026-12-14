import WordAccept
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Encoding Joint.Effective.Geometric
variable {r : RawInstance} {S : PlainSystem Nat r.2.1}

def inputWorld (D k : Nat) : World :=
  ⟨List Bool,Bool,clockSize D k,baseEnv D k⟩

theorem input_bb (hd : 2 ≤ D) (k : Nat) : BB (inputWorld D k) id := by
  have l : Elementary (clockSize D k) (fun w => w.length) :=
    initial fun w => by simpa [clockSize,budget] using elementary_budget_le_bvass_time hd w.length 0 k
  have m : Build (clockSize D k) (baseEnv D k) (baseEnv D k false) := by
    apply Build.var
    simpa [baseEnv] using l
  apply BB.lengthCode _ l
  apply m.reverse.ext
  intro w; simp [baseEnv,bits]; rfl

theorem clock_nb (D k : Nat) : NB (inputWorld D k) (clockSize D k) := by
  refine ⟨initial fun _ => Nat.le_refl _, Build.var (G := baseEnv D k) true ?_⟩
  apply initial
  intro w
  change (unary (clockSize D k w)).length ≤ clockSize D k w
  simp [unary]

theorem reachability_bound_of_box_limit (hd : 2 ≤ D) (lim : BoxLimit d D k) :
    InFWithIteratedPadding (2*D-1) (language (some d)) := by
  have w := input_bb hd k
  have u := (clock_nb D k).mul ((NB.const 2).pow w.len)
  let R := fun (x : List Bool) (r : RawInstance) =>
    r.2.1 = d ∧ Well r ∧ BoxRaw (clockSize D k x * 2^x.length) r
  have b : PB (inputWorld D k) (fun x => ∃ r, decode x = some r ∧ R x r) := by
    apply decode_test w R
    intro Y p r _ h
    apply (h.2.1.eq (NB.const d)).guard
    intro Z q g
    have m := (stable_nat.prod (stable_nat.prod (stable_list.prod
      (stable_nat.prod stable_list)))) h q
    exact (well_test d m g).and (box_test d m g (u.pull (p.comp q)))
  apply time_bound_of_recognizer (k := k) hd
  refine ⟨_,b,?_⟩
  intro x
  change flag (∃ r, decode x = some r ∧ R x r) ≠ [] ↔ _
  simp only [flag]
  split
  · next h =>
      obtain ⟨r,e,a,l,v⟩ := h
      exact iff_of_true (by simp) ⟨r,e,by intro i hi; cases hi; exact a,box_accept l v⟩
  · next h =>
      refine iff_of_false (by simp) ?_
      rintro ⟨r,e,g,m⟩
      have hit := lim _ _ e (g _ rfl) m
      obtain ⟨S,p,x',f,t,_⟩ := m
      exact h ⟨r,e,g _ rfl,read_ok.mpr ⟨S,p,x',f,t⟩,hit⟩

theorem bvass_reachability_in_F_two_d_plus_one (hd : 1 ≤ d) : InFWithIteratedPadding (2*d+1) (language (some d)) := by
  obtain ⟨k,h⟩ := box_limit_of_node_count hd
  rw [show 2*d+1 = 2*(d+1)-1 by omega]
  exact reachability_bound_of_box_limit (by omega) h

end AckermannBVASS.ClockTM
