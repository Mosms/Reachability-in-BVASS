import Charges

namespace AckermannBVASS.Siblings
open Trees Rows Relations

theorem actual_project (sub : Fin k → Fin n) {sel : Fin n → Fin d} {T : Table D d q}
    (h : Actual sel T b p z) :
    Actual (fun i => sel (sub i)) T (project sub b) p (project sub z) := by
  induction h with
  | hit le => exact .hit (fun j => le (sub j))
  | single e eq _ ih => exact .single e (fun j => eq (sub j)) ih
  | pair e t eq _ ih => exact .pair e t (fun j => eq (sub j)) ih

structure Prior (D d q n : Nat) where
  size : Nat
  sub : Fin size → Fin n
  fails : Sets D d q
  hit : Fin q → Vec size → Bool

variable (sel : Fin n → Fin d) (T : Table D d q) (b : Vec n)
    (P : List (Prior D d q n)) (M : List (Mark q n))

def previous (p : Fin q) := Form.union P (fun t => t.fails p)
def clearAt (p : Fin q) (z : Vec n) := P.all fun t => t.hit p (project t.sub z)

structure History : Prop where
  real : Real sel T M
  cover : ∀ t ∈ P, coversOn sel t.sub T M
  error : ∀ t ∈ P, ∀ p x, (t.fails p).atVec x ↔ Reach (system T) p x ∧
    ¬ Actual (fun i => sel (t.sub i)) T (project t.sub b) p (project t.sub (project sel x))
  test : ∀ t ∈ P, ∀ p z, t.hit p z = true ↔
    Actual (fun i => sel (t.sub i)) T (project t.sub b) p z

def Includes (S : LinearPresentation n) :=
  ∀ c ∈ S, ∀ v ∈ c.2, v ≠ zero n → ∃ t ∈ P, ∀ j, v j = 0 ↔ ∃ i, t.sub i = j

variable {sel T b P M}

theorem prior_safe (h : History sel T b P M) (hx : (previous P p).atVec x) :
    Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x) := by
  obtain ⟨t,ht,fail⟩ := (Form.union_spec ..).mp hx
  obtain ⟨run,no⟩ := (h.error t ht p x).mp fail
  exact ⟨run,fun a => no (actual_project t.sub a)⟩

theorem prior_clear (h : History sel T b P M) (hx : Reach (system T) p x) :
    clearAt P p (project sel x) = true ↔ ¬ (previous P p).atVec x := by
  rw [clearAt,List.all_eq_true,previous,Form.union_spec]
  constructor
  · rintro all ⟨t,ht,e⟩
    exact ((h.error t ht p x).mp e).2 ((h.test t ht p _).mp (all t ht))
  · intro no t ht
    apply (h.test t ht p _).mpr
    exact Classical.byContradiction fun fail => no ⟨t,ht,(h.error t ht p x).mpr ⟨hx,fail⟩⟩

theorem prior_box {S : LinearPresentation n} (solve : Unary.Solver D d) (h : History sel T b P M)
    (incl : Includes P S) (cov : ∀ p x, Reach (system T) p x → S.holds (project sel x)) :
    Smaller solve sel T b (boxBase solve sel T b M) S (previous P) M := by
  refine ⟨cov,fun u hu => entry solve sel T b M u (List.mem_append_left _ hu),?_,?_⟩
  · intro c hc v hv nz p x hx
    obtain ⟨t,ht,eq⟩ := incl c hc v hv nz
    obtain ⟨y,hy,dom⟩ := h.cover t ht p x hx
    refine ⟨y,hy,?_⟩
    intro j e
    obtain ⟨i,rfl⟩ := (eq j).mp e
    exact dom i
  · intro c hc v hv nz p x hx no high
    obtain ⟨t,ht,eq⟩ := incl c hc v hv nz
    have all := (prior_clear h hx).mpr no
    have hit := (h.test t ht p _).mp (List.all_eq_true.mp all t ht)
    refine lifted solve (h.cover t ht) hit ?_
    intro j missing
    exact Nat.le_of_lt (high j (Nat.pos_of_ne_zero (fun e => missing ((eq j).mp e))))

end AckermannBVASS.Siblings
