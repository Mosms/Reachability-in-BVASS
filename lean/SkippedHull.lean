import BoundedSkip

namespace AckermannBVASS.Inventory
open Rows Rank

theorem skipped {T : Table D d q} {G : Fin m → Effect d} (bin : Binary (system T))
    (paid : ∀ p w, EffectWalk (short T k) p p w → Hull G (wordEffect w))
    {t u : Tree d (Fin q)} (h : t.Pruning u) (validT : t.Valid (system T))
    (high : t.height ≤ k+1) (validU : u.Valid (system T)) :
    Hull G (difference t.root.2 u.root.2) := by
  let m₁ (v w : Tree d (Fin q)) := v.Valid (system T) → v.height ≤ k+1 → w.Valid (system T) →
    Hull G (difference v.root.2 w.root.2)
  let m₂ (vs ws : List (Tree d (Fin q))) :=
    (∀ v ∈ vs, v.Valid (system T) ∧ v.height ≤ k+1) → (∀ w ∈ ws, w.Valid (system T)) →
    Hull G
      (difference (sumList (vs.map (fun v => v.root.2))) (sumList (ws.map (fun w => w.root.2))))
  refine Tree.Pruning.rec (motive_1 := fun v w _ => m₁ v w)
    (motive_2 := fun vs ws _ => m₂ vs ws) ?_ ?_ ?_ ?_ h validT high validU
  · intro ts us τ z x y _ ih vx le vy
    rw [Tree.Valid] at vx vy
    have eq : difference x y =
        difference (sumList (ts.map (fun v => v.root.2))) (sumList (us.map (fun w => w.root.2))) := by
      funext j
      have hx := vx.2.2.1 j
      have hy := vy.2.2.1 j
      simp only [difference]
      omega
    change Hull G (difference x y)
    rw [eq]
    exact ih (fun t ht => ⟨vx.2.2.2 t ht,Nat.le_succ_of_le (Tree.height_node_le.mp le t ht)⟩) vy.2.2.2
  · intro t v u sub state _ ih vv le vu
    obtain ⟨vc,lc,w,path,e⟩ := below bin sub vv le
    rw [state] at path
    have closed : Hull G (difference v.root.2 t.root.2) := e ▸ paid _ _ path
    have eq : difference v.root.2 u.root.2 =
        addEffect (difference v.root.2 t.root.2) (difference t.root.2 u.root.2) := by
      funext j
      simp only [difference,addEffect]
      omega
    change Hull G (difference v.root.2 u.root.2)
    rw [eq]
    exact closed.add (ih vc lc vu)
  · intro _ _
    exact Hull.zero G
  · intro x y xs ys _ _ one rest hx hy
    have a := one (hx x (by simp)).1 (hx x (by simp)).2 (hy y (by simp))
    have b := rest (fun v hv => hx v (by simp [hv])) (fun w hw => hy w (by simp [hw]))
    change Hull G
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

end AckermannBVASS.Inventory
