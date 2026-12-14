import Anchor

namespace AckermannBVASS.Eliminate
open Directions Siblings

def Strict (H : Fin m → Effect d) (a : Effect d) :=
  IntegerEffectSpan H a ∧ ∀ h, Separator id H h → 0 < dot h a

variable {H : Fin m → Effect d} {a : Effect d}

def aug (H : Fin m → Effect d) (a : Effect d) : Fin (m+1) → Effect d :=
  Fin.cases (negEffect a) H

theorem Strict.feasible (h : Strict H a) : ∃ u, Valid id (aug H a) u := by
  apply Classical.byContradiction
  intro no
  obtain ⟨g,sep⟩ := exists_separator (full_closed _) no
  obtain ⟨sign,cone,proper⟩ := (criterion ..).mp sep
  have n := cone 0
  have minus : dot g (aug H a 0) = -dot g a := by
    have eq : aug H a 0 = fun i => (-1 : Int) * a i := by funext i; simp [aug,negEffect]
    rw [eq,swap,dot_mul,swap a,Int.neg_one_mul]
  have pos (i : Fin _) : 0 ≤ dot g (H i) := by simpa [aug] using cone i.succ
  have nz : ¬ ∀ i, dot g (H i) = 0 := by
    intro van
    obtain ⟨x,hx⟩ := h.1
    have zero : dot g a = 0 := by
      rw [← hx,composition,show (fun i => dot g (H i)) = fun _ => 0 from funext van,dot_zero]
    apply proper
    intro i
    cases i using Fin.cases with
    | zero => omega
    | succ j => simpa [aug] using van j
  have := h.2 g ((criterion ..).mpr ⟨sign,pos,nz⟩)
  omega

theorem Strict.weights (h : Strict H a) : ∃ k : Nat, 0 < k ∧ ∃ u : Vec m,
    (∀ i, 0 < u i) ∧ weightedEffect H (intVec u) = scaleEffect k a := by
  obtain ⟨u,ok⟩ := h.feasible
  refine ⟨u 0,ok.1 _,fun i => u i.succ,fun i => ok.1 _,?_⟩
  funext j
  have eq := ok.2 j
  have seen : Directions.seen (id : Fin d → Fin d) j = true := (seen_spec ..).mpr ⟨j,rfl⟩
  simp [seen,Int.mul_neg,weightedEffect,List.ofFn_succ,intVec,aug,negEffect] at eq
  simp only [weightedEffect,intVec,scaleEffect]
  omega

theorem Strict.tail {T : Rows.Table D d q} (h : Strict H a) (N : Residue.Network T H)
    (tour : Tour N) (p : Fin q) : TailEffect (Tail.edge T) p H a := by
  obtain ⟨k,hk,u,pos,eq⟩ := h.weights
  obtain ⟨_,visit⟩ := tour
  obtain ⟨v,walk⟩ := N.back p
  have t := visit.connect walk (N.out p)
  exact tailEffect_of_tour t (t.offset_in_span (N.cycles p)) h.1 k hk
    (intVec u) (fun i => Int.ofNat_lt.mpr (pos i)) eq

end AckermannBVASS.Eliminate
