import Fibres

namespace AckermannBVASS.Siblings
open Trees Rows Relations

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
  (b : Vec n) (H : Nat) (F E : Sets D d q) (M : List (Mark q n))

def augment := marks sel H F solve ++ M

def errors (p : Fin q) :=
  Form.union [true,false] fun i => if i then E p else
    selectBox sel H F (fun r v => !success solve sel T M b r v) p

theorem errors_spec (p : Fin q) (x : Vec d) :
    (errors solve sel T b H F E M p).atVec x ↔
    (E p).atVec x ∨ ((F p).atVec x ∧ inside sel H x ∧ Fails solve sel T M b p x) := by
  rw [errors,Form.union_spec]
  simp [select_spec,Fails,or_comm]

structure Separation : Prop where
  real : Real sel T M
  boxExact : ∀ p x, inside sel H x → ((F p).atVec x ↔ Reach (system T) p x)
  outside : ∀ p x, Reach (system T) p x → ¬ inside sel H x → listed sel M p x
  safe : ∀ p x, (E p).atVec x → Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)
  small : ∀ p x, Reach (system T) p x → ¬ Actual sel T b p (project sel x) →
    ¬ (E p).atVec x → inside sel H x

variable {sel T b H F E M}

theorem separated (data : Separation sel T b H F E M) :
    let N := augment solve sel H F M
    N.length ≤ q*(H+1)^n + M.length ∧ Real sel T N ∧
    (∀ p x, Reach (system T) p x → listed sel N p x) ∧
    (∀ p z, (p,z) ∈ minimal N ↔ Minimal (projection sel T p) z) ∧
    (∀ p z, success solve sel T N b p z = true ↔ Actual sel T b p z) ∧
    (∀ p x, (errors solve sel T b H F E N p).atVec x ↔
      Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)) := by
  let N := augment solve sel H F M
  have real : Real sel T N := by
    rintro ⟨p,v⟩ h
    rcases List.mem_append.mp h with mem | mem
    · obtain ⟨x,hx,le,rfl⟩ := (marks_spec ..).mp mem
      exact ⟨x,(data.boxExact p x le).mp hx,rfl⟩
    · exact data.real _ mem
  have all (p x) (h : Reach (system T) p x) : listed sel N p x := by
    by_cases le : inside sel H x
    · exact ⟨(p,project sel x),List.mem_append_left _ ((marks_spec ..).mpr
        ⟨x,(data.boxExact p x le).mpr h,le,rfl⟩),rfl,fun _ => Nat.le_refl _⟩
    · exact listed_mono (List.subset_append_right ..) (data.outside p x h le)
  have eq (p v) : success solve sel T N b p v = true ↔ Actual sel T b p v :=
    ⟨actual_of_success real,success_of_actual solve all⟩
  refine ⟨?_,real,all,minimal_spec real all,eq,?_⟩
  · rw [augment,List.length_append]
    exact Nat.add_le_add_right (marks_size ..) _
  intro p x
  unfold N at eq
  rw [errors_spec,Fails,Bool.eq_false_iff,ne_eq,eq]
  constructor
  · rintro (e | ⟨h,le,bad⟩)
    · exact data.safe p x e
    · exact ⟨(data.boxExact p x le).mp h,bad⟩
  · rintro ⟨h,bad⟩
    by_cases e : (E p).atVec x
    · exact .inl e
    have le := data.small p x h bad e
    exact .inr ⟨(data.boxExact p x le).mpr h,le,bad⟩

end AckermannBVASS.Siblings
