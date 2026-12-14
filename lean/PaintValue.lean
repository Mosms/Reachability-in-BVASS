import PaintRules

namespace AckermannBVASS.Paint
open Eliminate

def Below (g : Effect d) (B : Nat) (t : Tree d Q) :=
  ∀ u : Tree d Q, u.Subtree t → (dot g (intVec u.root.2)).natAbs ≤ B

theorem trans {t u v : Tree d Q} (h : t.Subtree u) (l : u.Subtree v) : t.Subtree v := by
  induction l with
  | self => exact h
  | descend mem _ ih => exact .descend mem ih

theorem sum_eq {g : Effect d} {xs ys : List (Vec d)}
    (e : (xs.map fun x => dot g (intVec x)) = (ys.map fun x => dot g (intVec x))) :
    dot g (intVec (sumList xs)) = dot g (intVec (sumList ys)) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at e
    | cons y ys =>
      obtain ⟨h,m⟩ := List.cons.inj e
      change dot g (intVec x) = dot g (intVec y) at h
      rw [sumList_cons,sumList_cons,Charts.add_eval,Charts.add_eval,h,ih m]

theorem value {g : Effect d} {B : Nat} {f : Fin n → Fin q} {code : Fin q → Vec d → Fin n}
    {t u : Tree d (Fin n)} {S : System (Fin n) d}
    (dist : ∀ i x y, code i x = code i y → (dot g (intVec x)).natAbs ≤ B →
      dot g (intVec x) = dot g (intVec y))
    (pr : t.Pruning u) (painted : Painted f code t) (valid : t.Valid S) (out : u.Valid S)
    (low : Below g B u) : dot g (intVec t.root.2) = dot g (intVec u.root.2) := by
  let tree := fun a b : Tree d (Fin n) => Painted f code a → a.Valid S → b.Valid S →
    Below g B b → dot g (intVec a.root.2) = dot g (intVec b.root.2)
  let forest := fun as' bs : List (Tree d (Fin n)) =>
    (∀ a ∈ as', Painted f code a ∧ a.Valid S) → (∀ b ∈ bs, b.Valid S ∧ Below g B b) →
    (as'.map fun a => dot g (intVec a.root.2)) = (bs.map fun b => dot g (intVec b.root.2))
  refine Tree.Pruning.rec (motive_1 := fun a b _ => tree a b)
    (motive_2 := fun as' bs _ => forest as' bs) ?_ ?_ ?_ ?_ pr painted valid out low
  · intro ts us τ z x y _ ih pt vt vu lo
    have eq := ih (fun a h => ⟨fun v sub => pt v (.descend h sub),Tree.valid_child vt h⟩)
      (fun b h => ⟨Tree.valid_child vu h,fun v sub => lo v (.descend h sub)⟩)
    have sums := sum_eq (g := g) (xs := ts.map fun t => t.root.2) (ys := us.map fun t => t.root.2)
      (by simpa [Function.comp_def] using eq)
    rw [Tree.Valid] at vt vu
    have hx : intVec x = addEffect (addEffect τ.update (intVec z))
        (intVec (sumList (ts.map fun t => t.root.2))) := funext vt.2.2.1
    have hy : intVec y = addEffect (addEffect τ.update (intVec z))
        (intVec (sumList (us.map fun t => t.root.2))) := funext vu.2.2.1
    change dot g (intVec x) = dot g (intVec y)
    rw [hx,hy,Restrict.eval_add,Restrict.eval_add,sums,Restrict.eval_add,Restrict.eval_add]
  · intro a v b sub e _ ih pt vt vb lo
    have va : a.Valid S := by
      clear e ih pt
      induction sub with
      | self => exact vt
      | descend h _ step => exact step (Tree.valid_child vt h)
    have h := ih (fun w rel => pt w (trans rel sub)) va vb lo
    have same := pt a sub
    rw [e] at same
    have small := lo b (.self _)
    exact (dist _ _ _ (same.symm.trans (pt v (.self _))) (h ▸ small)).symm.trans h
  · intro _ _
    rfl
  · intro a b as' bs _ _ ih rest ha hb
    obtain ⟨pa,va⟩ := ha a List.mem_cons_self
    obtain ⟨vb,lo⟩ := hb b List.mem_cons_self
    rw [List.map_cons,List.map_cons,ih pa va vb lo,
      rest (fun x m => ha x (List.mem_cons_of_mem _ m)) (fun y m => hb y (List.mem_cons_of_mem _ m))]

end AckermannBVASS.Paint
