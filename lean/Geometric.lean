import ActiveReal
namespace AckermannBVASS.Joint.PlaneRank
open Scheme
variable {V : OrdinaryVASS d}

theorem widen (ok : Complete V m) (le : m ≤ n) : Complete V n :=
  fun _ _ _ _ t => Real.up (ok _ _ _ _ t) le

theorem embed {L : List (Fin V.states)} {i j : Fin L.length}
    (h : legal (induced V L) i j bs = true) :
    legal V (L.get i) (L.get j) bs = true := by
  induction bs generalizing i with
  | nil =>
    have eq : i = j := beq_iff_eq.mp h
    simp [legal,eq]
  | cons b bs ih =>
    obtain ⟨r,g,e,t⟩ := (legal_cons ..).mp h
    refine (legal_cons ..).mpr ⟨_,?_,e.imp_right (congrArg L.get),ih t⟩
    clear t e ih h
    generalize b.word = w at *
    induction g with
    | nil => exact .nil
    | cons a _ ih => exact .cons ((edge ..).mp a) ih

theorem inside {L : List (Fin V.states)} (ok : Complete (induced V L) m)
    (h : Within V L p x q y) : Real V p q (intVec x) (intVec y) m := by
  obtain ⟨i,j,rfl,rfl,t⟩ := h
  obtain ⟨bs,g,r⟩ := ok _ _ _ _ t
  exact ⟨bs,embed g,r⟩

theorem separated (C : Cut V) (a : Complete (induced V C.left) m)
    (b : Complete (induced V C.right) n) : Complete V (m+1+n) := by
  intro p q x y t
  rcases (cut_spec C p q x y).mp t with h|h|⟨i,u,j,v,l,e,r⟩
  · exact (inside a h).up (by omega)
  · exact (inside b h).up (by omega)
  · obtain ⟨w,g⟩ := OrdinaryVASS.step_iff.mp e
    have z : Fits V (i,u) (j,v) 1 := single (e := w) g
    exact ((inside a l).cat z).cat (inside b r)

theorem inactive {A : OrdinaryVASS (d+1)} {j : Fin (d+1)} (conn : Strong A)
    (zero : ¬ Visible A j) (ok : Complete (A.projectBounded j (2*fare A)) K) : Complete A K := by
  intro p q x y t
  obtain ⟨u,v,l,e,g⟩ := (delete_inert conn zero).mp t
  exact restore_real l e (ok _ _ _ _ g)

open Effective

def geometric {d : Nat} (V : OrdinaryVASS d) (ok : Rank V 2) : {m : Nat // Complete V m} := by
  match d with
  | 0 =>
    have z : zeroRank V = true := List.all_eq_true.mpr (fun _ _ =>
      (effectEq_correct ..).mpr (funext fun j => Fin.elim0 j))
    exact ⟨_,zero_complete V z (Nat.le_refl _)⟩
  | d+1 =>
    by_cases c : strong V = true
    · have conn := (strong_spec ..).mp c
      match e : (List.finRange (d+1)).find? (inert V) with
      | some j =>
        let A := PlaneRank.geometric (V.projectBounded j (2*fare V)) (projected_rank j _ ok)
        exact ⟨A.val,inactive conn ((inert_spec ..).mp (List.find?_some e)) A.property⟩
      | none =>
        have live : active V := by
          intro j
          have no := List.find?_eq_none.mp e j (List.mem_finRange _)
          exact Classical.byContradiction fun bad => no ((inert_spec ..).mpr bad)
        let B := width V (buffer V)
        let A := fun j => PlaneRank.geometric (V.projectBounded j B) (projected_rank j B ok)
        let K := ((List.finRange (d+1)).map (fun j => (A j).val)).sum
        have ready : Ready V B K := fun i => widen (A i).property
          (Siblings.summand (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
        exact ⟨_,active_real ok conn live ready⟩
    · let C := Effective.cut V (fun h => c ((strong_spec ..).mpr h))
      let a := PlaneRank.geometric (induced V C.left) (Joint.rank V _ ok)
      let b := PlaneRank.geometric (induced V C.right) (Joint.rank V _ ok)
      exact ⟨_,separated C a.property b.property⟩
termination_by (d,V.states)
decreasing_by
  all_goals first | exact Prod.Lex.left _ _ (Nat.lt_succ_self _) |
    exact Prod.Lex.right _ C.l | exact Prod.Lex.right _ C.r
end AckermannBVASS.Joint.PlaneRank
