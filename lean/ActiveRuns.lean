import ActiveLeaves

namespace AckermannBVASS.Active
open Rows Rank Trees Relations Residue

variable (solve : Unary.Solver D d) (le : d ≤ D) (T : Table D d q)
local notation "U" => table solve le T

theorem pair (p s r : Fin q) (a : Effect d) :
    ((Siblings.roots U).pair p s r a ∨ (Siblings.roots U).pair s p r a) ↔
    ((Siblings.roots T).pair p s r a ∨ (Siblings.roots T).pair s p r a) :=
  or_congr (nonleaf solve le T (by simp) r a) (nonleaf solve le T (by simp) r a)

theorem original (bin : Binary (system T)) (run : Reach (system U) p x) :
    Reach (system T) p x := by
  obtain ⟨k,t⟩ := bounded_rank (binary solve le T bin) (fun _ _ => False) run
  have h : AtMost (Siblings.roots T) k p x := by
    clear run
    induction t with
    | start e => exact ((leaf solve le T ..).mp e).2
    | up _ ih => exact .up ih
    | one e _ eq ih => exact .one ((nonleaf solve le T (by simp) _ _).mp e) ih eq
    | two e _ _ eq l r => exact .two ((pair solve le T ..).mp e) l r eq
  exact Rank.sound (fun _ _ h => h.elim) h

def Mixed (p : Fin q) (x : Vec d) := AtMost (Siblings.roots T) 0 p x ∨ Reach (system U) p x

theorem at_side (s : side T p) (mix : Mixed solve le T p x) : Reach (system U) p x := by
  rcases mix with unary | h
  · exact Rank.sound (Z := fun _ _ => False) (fun _ _ h => h.elim)
      (.start ((leaf solve le T p x).mpr ⟨s,unary⟩))
  · exact h

theorem split (bin : Binary (system T)) (run : Reach (system T) p x) :
    Mixed solve le T p x := by
  obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
  clear run
  induction t with
  | start e => exact .inl (.start e)
  | up _ ih => exact ih
  | @one p r a k x z e _ eq ih =>
    rcases ih with unary | ⟨t,rt,vt⟩
    · exact .inl (.one e unary eq)
    right
    apply applyRule ((nonleaf solve le T (ps := [p]) (by simp) r a).mpr e)
      [t] (by simp [rt]) (by simp [vt])
    intro j
    have := eq j
    simp [sumList,rt]
    omega
  | @two p s r a k x y z e _ _ eq l u =>
    have hx := at_side solve le T ⟨s,r,a,e.symm⟩ l
    have hy := at_side solve le T ⟨p,r,a,e⟩ u
    right
    rcases (pair solve le T ..).mpr e with h | h
    · exact Rank.join h hx hy eq
    · exact Rank.join h hy hx (fun j => by have := eq j; omega)

theorem same_edges (bin : Binary (system T)) : Tail.edge U = Tail.edge T := by
  funext p r a
  apply propext
  have wrap (V : Table D d q) (s : Fin q) (y : Vec d) :
      AtMost (grammar (system V) (Reach (system V))) 0 s y ↔ Reach (system V) s y :=
    ⟨Rank.sound (fun _ _ h => h),fun h => .start (.inl h)⟩
  unfold Tail.edge Batch.edge
  apply or_congr (nonleaf solve le T (by simp) _ _)
  constructor
  · rintro ⟨s,b,y,h,t,eq⟩
    exact ⟨s,b,y,(pair solve le T ..).mp h,(wrap ..).mpr
      (original solve le T bin ((wrap ..).mp t)),eq⟩
  · rintro ⟨s,b,y,h,t,eq⟩
    exact ⟨s,b,y,(pair solve le T ..).mpr h,(wrap ..).mpr
      (at_side solve le T ⟨p,r,b,h⟩ (split solve le T bin ((wrap ..).mp t))),eq⟩

def restore (bin : Binary (system T)) (A : Reindex.Full U) : Reindex.Full T where
  form p := Form.union [true,false] fun i =>
    if i then Strata.levels T solve le 0 p else A.form p
  spec p x := by
    rw [Form.union_spec]
    constructor
    · rintro ⟨i,_,h⟩
      cases i with
      | true => exact Rank.sound (fun _ _ h => h.elim) ((Strata.levels_spec T solve le 0 p x).mp h)
      | false => exact original solve le T bin ((A.spec p x).mp h)
    · intro h
      rcases split solve le T bin h with t | t
      · exact ⟨true,by simp,(Strata.levels_spec T solve le 0 p x).mpr t⟩
      · exact ⟨false,by simp,(A.spec p x).mpr t⟩

end AckermannBVASS.Active
