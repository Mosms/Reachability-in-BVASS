import Bootstrap

namespace AckermannBVASS.Store
open Siblings Rows Rank Trees Relations

variable (solve : Unary.Solver D d) (sel : Fin n → Fin d) (T : Table D d q)
    (b : Vec n) (H : Nat) (E : Sets D d q) (eligible clear : Fin q → Vec n → Bool)
    (M : List (Mark q n))

structure Geometry : Prop where
  real : Real sel T M
  outside : ∀ p x, Reach (system T) p x → ¬ inside sel H x → listed sel M p x
  small : ∀ p x, Reach (system T) p x → Fails solve sel T M b p x → ¬ stop E p x → inside sel H x
  charge : ∀ p x, Reach (system T) p x → inside sel H x → eligible p (project sel x) = true
  lift : ∀ p v, (∀ j, v j ≤ H) → eligible p v = true → Actual sel T b p v → projection sel T p v
  safe : ∀ p x, stop E p x → Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)
  smaller : ∀ p x, Reach (system T) p x → (clear p (project sel x) = true ↔ ¬ stop E p x)

def finalMarks := compute solve sel T b H (fun z => eligible z.1 z.2) (initial sel T H E solve M)
def filterAt (p : Fin q) (v : Vec n) :=
  !success solve sel T (finalMarks solve sel T b H E eligible M) b p v && clear p v

def residual := compiled H (filterAt solve sel T b H E eligible clear M) sel T E

variable {solve sel T b H E eligible clear M}

theorem prepare (g : Geometry solve sel T b H E eligible clear M) :
    Inputs solve sel T b H (stop E) (fun z => eligible z.1 z.2) (initial sel T H E solve M) := by
  obtain ⟨sub,_,real,init⟩ := initial_spec sel T H E solve M g.real (fun p x h => (g.safe p x h).1)
  refine ⟨real,fun p x h out => listed_mono sub (g.outside p x h out),?_,g.charge,init,?_,g.safe⟩
  · intro p x h fail ne
    refine g.small p x h (Bool.eq_false_iff.mpr ?_) ne
    exact fun hit => Bool.noConfusion ((grow sub hit).symm.trans fail)
  · intro N valid z hz active
    obtain ⟨mem,charge⟩ := List.mem_filter.mp hz
    exact g.lift _ _ ((box_mem _).mp mem) charge
      (actual_of_success valid (Bool.and_eq_true _ _ |>.mp active).2)

theorem change_guard {U V : Fin q → Vec d → Prop}
    (safe : ∀ p x, stop E p x → Reach (system T) p x)
    (imp : ∀ p x, Reach (system T) p x → U p x → V p x)
    (t : Cut (Siblings.roots T) (stop E) U p x) :
    Cut (Siblings.roots T) (stop E) V p x := by
  induction t with
  | cut h => exact .cut h
  | start h e => exact .start (imp _ _ (Cut.sound (.start h e) safe) h) e
  | one h e t eq ih => exact .one (imp _ _ (Cut.sound (.one h e t eq) safe) h) e ih eq
  | two h e t u eq l r => exact .two (imp _ _ (Cut.sound (.two h e t u eq) safe) h) e l r eq

theorem stage (g : Geometry solve sel T b H E eligible clear M) (bin : Binary (system T)) :
    let N := finalMarks solve sel T b H E eligible M
    let f := filterAt solve sel T b H E eligible clear M
    N.length ≤ 2*(q*(H+1)^n) + M.length ∧ Real sel T N ∧
    (∀ p x, Reach (system T) p x → listed sel N p x) ∧
    (∀ p z, (p,z) ∈ minimal N ↔ Minimal (projection sel T p) z) ∧
    (∀ p z, success solve sel T N b p z = true ↔ Actual sel T b p z) ∧
    (∀ G : Sets D d (index q n H f).length,
      (∀ i x, (G i).atVec x ↔ Reach (system (residual solve sel T b H E eligible clear M)) i x) →
      ∀ p x, (answer H f E G p).atVec x ↔
        Reach (system T) p x ∧ ¬ Actual sel T b p (project sel x)) := by
  let N := finalMarks solve sel T b H E eligible M
  let f := filterAt solve sel T b H E eligible clear M
  obtain ⟨len,real,all,minima,actual,failed⟩ := output (prepare g) bin
  refine ⟨?_,real,all,minima,actual,?_⟩
  · have := (initial_spec sel T H E solve M g.real (fun p x h => (g.safe p x h).1)).2.1
    unfold finalMarks
    omega
  intro G exactAt p x
  rw [answer_spec H f sel T E G exactAt,failed]
  have safe := fun p x h => (g.safe p x h).1
  have eq (p x) (h : Reach (system T) p x) :
      kept sel (allowAt q n H f) p x ↔ retained solve sel T b H (stop E) N p x := by
    simp only [kept,allowAt,f,filterAt,Bool.and_eq_true,Bool.not_eq_true',g.smaller p x h]
    rfl
  exact ⟨change_guard safe (fun p x h => (eq p x h).mp),
    change_guard safe (fun p x h => (eq p x h).mpr)⟩

end AckermannBVASS.Store
