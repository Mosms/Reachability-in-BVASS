import Primal

namespace AckermannBVASS.Eliminate
open Directions

def mix (s t : Int) (h g : Effect d) := addEffect (fun i => s * h i) (fun i => t * g i)

theorem mix_dot (s t : Int) (h g x : Effect d) :
    dot (mix s t h g) x = s * dot h x + t * dot g x := by
  rw [mix,dot_add,dot_mul,dot_mul]

theorem mix_balance (H : Fin m → Effect d) (s t : Int) (r l : Row m) (h g : Effect d)
    (x : Effect m) :
    balance H (combine s t r l) (mix s t h g) x =
      s * balance H r h x + t * balance H l g x := by
  simp only [balance,combine,mix_dot,Int.mul_add]
  omega

variable {sel : Fin n → Fin d} {H : Fin m → Effect d} {w : Vec d}

theorem certify (dir : Tail.Direction sel w) (h : Consequence (system sel H) r) :
    ∃ z, Cert sel H w r z := by
  induction h with
  | base mem => exact base dir mem
  | @mix s t r l ps pt _ _ ih ig =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := ig
    have ns := Int.le_of_lt ps
    have nt := Int.le_of_lt pt
    refine ⟨mix s t a b,?_,?_,?_⟩
    · intro j off
      exact Int.add_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos ns (ha.sign j off))
        (Int.mul_nonpos_of_nonneg_of_nonpos nt (hb.sign j off))
    · intro x hx
      rw [mix_balance]
      exact Int.add_nonneg (Int.mul_nonneg ns (ha.cost x hx)) (Int.mul_nonneg nt (hb.cost x hx))
    · have u := Int.mul_le_mul_of_nonneg_left ha.strict ns
      have v := Int.mul_le_mul_of_nonneg_left hb.strict nt
      rw [Int.mul_sub] at u v
      rw [mix_balance,mix_dot]
      change s*r.rhs+t*l.rhs ≤ _
      omega

structure Separator (sel : Fin n → Fin d) (H : Fin m → Effect d) (h : Effect d) : Prop where
  sign : ∀ j, seen sel j = false → h j ≤ 0
  cone : ∀ x, (∀ i, 0 ≤ x i) → 0 ≤ dot h (weightedEffect H x)
  proper : ∃ x, dot h (weightedEffect H x) ≠ 0

theorem exists_separator (closed : Siblings.Closed H sel) (miss : ¬ ∃ u, Valid sel H u) :
    ∃ h, Separator sel H h := by
  obtain ⟨w,⟨z,eq⟩,dir⟩ := closed
  rcases alternative (system sel H) ((List.finRange m).map (fun i => unitCoeff i 1)) with
    yes | ⟨r,h,pos,zero⟩
  · exact (miss (feasible sel H yes)).elim
  have all := vanishes r (fun j => zero _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩))
  obtain ⟨g,cert⟩ := certify dir h
  refine ⟨g,cert.sign,?_,?_⟩
  · intro x hx
    simpa [balance,all] using cert.cost x hx
  · have s := cert.strict
    rw [balance,all,← eq] at s
    by_cases e : dot g (weightedEffect H z) = 0
    · exact ⟨fun _ => 1,by omega⟩
    · exact ⟨z,e⟩

end AckermannBVASS.Eliminate
