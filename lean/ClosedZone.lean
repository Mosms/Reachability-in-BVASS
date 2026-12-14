import RayAssembly

namespace AckermannBVASS.Zone
open Rank Siblings Rows

abbrev Entire (T : Table D d q) (Z : Fin q → Vec d → Prop) :=
  Cut (roots T) (fun _ _ => False) Z

def Stable (T : Table D d q) (Z : Fin q → Vec d → Prop) :=
  ∀ p x, Z p x → Entire T Z p x

variable {T : Table D d q} {Z : Fin q → Vec d → Prop}

theorem safe (s : Stable T Z) (p x) (h : Z p x) : Reach (system T) p x :=
  (s p x h).sound (fun _ _ e => e.elim)

theorem small (bin : Binary (system T)) (n : Nat) : Stable T (Height.small (system T) n) := by
  rintro p x ⟨t,rt,valid,le⟩
  suffices Entire T (Height.small (system T) n) t.root.1 t.root.2 by simpa [rt] using this
  clear rt
  induction n generalizing t with
  | zero => have := t.height_pos; omega
  | succ n ih =>
   cases t with
   | node τ z y ts =>
    have parent : Height.small (system T) (n+1) τ.target y :=
      ⟨.node τ z y ts,rfl,valid,le⟩
    rw [Tree.Valid] at valid
    obtain ⟨⟨X,m,hz⟩,states,eq,kids⟩ := valid
    let a := addEffect τ.update (intVec z)
    have ruleAt : rule (system T) (ts.map (fun t => t.root.1)) τ.target a := by
      rw [states]; exact ⟨_,_,_,m,hz,rfl⟩
    have len : ts.length ≤ 2 := by simpa using (states ▸ bin _ m : (ts.map (fun t => t.root.1)).length ≤ 2)
    have step (j : Fin d) :
        (y j : Int) = a j + (sumList (ts.map (fun t => t.root.2)) j : Int) := eq j
    have child (u) (h : u ∈ ts) : Entire T (Height.small (system T) (n+1)) u.root.1 u.root.2 := by
      apply (ih u (kids u h) (Tree.height_node_le.mp le u h)).weaken
      rintro _ _ ⟨w,r,v,b⟩
      exact ⟨w,r,v,by omega⟩
    change Entire T _ τ.target y
    cases ts with
    | nil => exact .start parent (.inr ⟨_,ruleAt,by simpa [sumList] using step⟩)
    | cons u us =>
      cases us with
      | nil =>
        refine .one parent ruleAt (child u (by simp)) (fun j => ?_)
        simpa [sumList,Int.add_comm] using step j
      | cons v vs =>
        cases vs with
        | cons => simp at len
        | nil =>
          refine .two parent (.inl ruleAt) (child u (by simp)) (child v (by simp)) (fun j => ?_)
          have := step j
          simp [sumList] at this
          omega

theorem failed (bin : Binary (system T)) (b : Vec d) :
    Stable T (fun p x => Reach (system T) p x ∧ ¬ Actual id T b p x) := by
  rintro p x ⟨run,no⟩
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  clear run
  induction t with
  | start e => exact .start ⟨Rank.sound (fun _ _ f => f.elim) (.start e),no⟩ e
  | up _ ih => exact ih no
  | one e t eq ih =>
    refine .one ⟨Rank.sound (fun _ _ f => f.elim) (.one e t eq),no⟩ e (ih ?_) eq
    intro hit
    exact no (.single e (fun j => by simp; have := eq j; omega) hit)
  | two e l r eq il ir =>
    refine .two ⟨Rank.sound (fun _ _ f => f.elim) (.two e l r eq),no⟩ e (il ?_) (ir ?_) eq
    · intro hit
      exact no (.pair e (Rank.sound (fun _ _ f => f.elim) r) (fun j => by simp; have := eq j; omega) hit)
    · intro hit
      exact no (.pair e.symm (Rank.sound (fun _ _ f => f.elim) l) (fun j => by simp; have := eq j; omega) hit)

end AckermannBVASS.Zone
