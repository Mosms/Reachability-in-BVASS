import AckermannBVASS.Statements
import AckermannBVASS.Walks

namespace AckermannBVASS

def difference (x y : Vec d) : Effect d := fun j => (x j : Int) - (y j : Int)

theorem Tree.Subtree.context {S : System Q d} {u t : Tree d Q}
    (h : u.Subtree t) (valid : t.Valid S) :
    Context S u.root.1 u.root.2 t.root.1 t.root.2 := by
  induction h with
  | self => exact .hole
  | @descend v ts τ z x mem _ ih =>
    obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp mem
    rw [Tree.Valid] at valid
    obtain ⟨⟨X,rule,label⟩,states,equations,children⟩ := valid
    have sides : ∀ t ∈ L ++ R, t.Valid S := by
      intro t ht
      apply children
      rcases List.mem_append.mp ht with left | right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    have edge : SpineEdge S v.root.1 τ.target (spineEffect τ z (L ++ R)) :=
      ⟨τ,X,z,L,R,rule,label,rfl,by simpa using states.symm,sides,rfl⟩
    have eq (j : Fin d) : (x j : Int) = (v.root.2 j : Int) + spineEffect τ z (L ++ R) j := by
      have hj := equations j
      simp only [spineEffect,List.map_append,sumList_append,List.map_cons,sumList_cons,add] at hj ⊢
      omega
    exact (ih (children v mem)).trans (.cons edge eq .hole)

def ClosedContextEffect (S : System Q d) (e : Effect d) : Prop :=
  ∃ p x y, Context S p x p y ∧ difference y x = e

def ClosedContextMonoid (S : System Q d) (e : Effect d) : Prop :=
  ∃ es : List (Effect d), (∀ a ∈ es, ClosedContextEffect S a) ∧ wordEffect es = e

theorem ClosedContextMonoid.zero (S : System Q d) :
    ClosedContextMonoid S (fun _ => 0) :=
  ⟨[],by simp,by funext j; simp [wordEffect]⟩

theorem ClosedContextMonoid.singleton {S : System Q d} (h : ClosedContextEffect S e) :
    ClosedContextMonoid S e :=
  ⟨[e],by simpa,by funext j; simp [wordEffect]⟩

theorem ClosedContextMonoid.add {S : System Q d} {a b : Effect d}
    (ha : ClosedContextMonoid S a) (hb : ClosedContextMonoid S b) :
    ClosedContextMonoid S (addEffect a b) := by
  obtain ⟨as,closedA,eqA⟩ := ha
  obtain ⟨bs,closedB,eqB⟩ := hb
  refine ⟨as ++ bs,?_,by rw [wordEffect_append,eqA,eqB]⟩
  intro e he
  rcases List.mem_append.mp he with left | right
  · exact closedA e left
  · exact closedB e right

theorem Tree.Pruning.closed_difference {S : System Q d} {t u : Tree d Q}
    (h : t.Pruning u) (validT : t.Valid S) (validU : u.Valid S) :
    ClosedContextMonoid S (difference t.root.2 u.root.2) := by
  let m₁ (v w : Tree d Q) := v.Valid S → w.Valid S →
    ClosedContextMonoid S (difference v.root.2 w.root.2)
  let m₂ (vs ws : List (Tree d Q)) :=
    (∀ v ∈ vs, v.Valid S) → (∀ w ∈ ws, w.Valid S) →
    ClosedContextMonoid S
      (difference (sumList (vs.map (fun v => v.root.2))) (sumList (ws.map (fun w => w.root.2))))
  refine Tree.Pruning.rec (motive_1 := fun v w _ => m₁ v w)
    (motive_2 := fun vs ws _ => m₂ vs ws) ?_ ?_ ?_ ?_ h validT validU
  · intro ts us τ z x y _ ih vx vy
    rw [Tree.Valid] at vx vy
    have eq : difference x y =
        difference (sumList (ts.map (fun v => v.root.2))) (sumList (us.map (fun w => w.root.2))) := by
      funext j
      have hx := vx.2.2.1 j
      have hy := vy.2.2.1 j
      simp only [difference]
      omega
    change ClosedContextMonoid S (difference x y)
    rw [eq]
    exact ih vx.2.2.2 vy.2.2.2
  · intro t v u below state _ ih vv vu
    have ctx := below.context vv
    have vc : t.Valid S := by
      clear ctx state ih vu
      induction below with
      | self => exact vv
      | descend mem _ ih' => exact ih' (Tree.valid_child vv mem)
    have closed : ClosedContextEffect S (difference v.root.2 t.root.2) :=
      ⟨v.root.1,t.root.2,v.root.2,state ▸ ctx,rfl⟩
    have eq : difference v.root.2 u.root.2 =
        addEffect (difference v.root.2 t.root.2) (difference t.root.2 u.root.2) := by
      funext j
      simp only [difference,addEffect]
      omega
    change ClosedContextMonoid S (difference v.root.2 u.root.2)
    rw [eq]
    exact (ClosedContextMonoid.singleton closed).add (ih vc vu)
  · intro _ _
    exact ClosedContextMonoid.zero S
  · intro x y xs ys _ _ one rest hx hy
    have a := one (hx x (by simp)) (hy y (by simp))
    have b := rest (fun v hv => hx v (by simp [hv])) (fun w hw => hy w (by simp [hw]))
    change ClosedContextMonoid S
      (difference (sumList (x.root.2 :: xs.map (fun v => v.root.2)))
        (sumList (y.root.2 :: ys.map (fun w => w.root.2))))
    rw [sumList_cons,sumList_cons]
    have eq : difference (add x.root.2 (sumList (xs.map (fun v => v.root.2))))
        (add y.root.2 (sumList (ys.map (fun w => w.root.2)))) =
        addEffect (difference x.root.2 y.root.2)
          (difference (sumList (xs.map (fun v => v.root.2))) (sumList (ys.map (fun w => w.root.2)))) := by
      funext j
      simp only [difference,add,addEffect,Int.natCast_add]
      omega
    rw [eq]
    exact a.add b

end AckermannBVASS
