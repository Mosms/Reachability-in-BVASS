import Generate
namespace AckermannBVASS.Inventory
open Rank Rows Height
variable {T : Table D d q}

theorem small_up (h : small (system T) k p x) (l : k ≤ n) :
    small (system T) n p x := by
  obtain ⟨t,r,v,s⟩ := h
  exact ⟨t,r,v,Nat.le_trans s l⟩

theorem small_pair {S : System (Fin q) d} (e : rule S [p,r] v a)
    (h : small S k p x) (g : small S k r y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : small S (k+1) v z := by
  obtain ⟨t,rt,vt,ht⟩ := h
  obtain ⟨u,ru,vu,hu⟩ := g
  obtain ⟨b,X,w,m,ok,rfl⟩ := e
  exact ⟨.node ⟨[p,r],b,v⟩ w z [t,u],rfl,
    Tree.valid_node ⟨X,m,ok⟩ (by simp [rt,ru]) (fun j => by
      have := eq j; simp [sumList,rt,ru,addEffect,intVec] at this ⊢; omega)
      (by simp [vt,vu]),Tree.height_node_le.mpr (by simp [ht,hu])⟩

theorem short_step (e : short T k p r a) (h : small (system T) k p x)
    (eq : intVec z = addEffect (intVec x) a) : small (system T) (k+1) r z := by
  rcases e with e | ⟨s,b,y,slot,g,rfl⟩
  · obtain ⟨t,rt,vt,ht⟩ := h
    obtain ⟨b,X,w,m,ok,rfl⟩ := e
    exact ⟨.node ⟨[p],b,r⟩ w z [t],rfl,
      Tree.valid_node ⟨X,m,ok⟩ (by simp [rt]) (fun j => by
        have := congrFun eq j; simp [sumList,rt,addEffect,intVec] at this ⊢; omega)
        (by simp [vt]),Tree.height_node_le.mpr (by simp [ht])⟩
  rcases slot with e | e
  · exact small_pair e h g (fun j => by
      have := congrFun eq j; simp only [intVec,addEffect] at this; omega)
  exact small_pair e g h (fun j => by
    have := congrFun eq j; simp only [intVec,addEffect] at this; omega)

theorem short_height (path : EffectWalk (short T k) p r u)
    (tr : Trace (intVec x) u (intVec y)) (h : small (system T) n p x) (l : k ≤ n) :
    small (system T) (n+u.length) r y := by
  induction path generalizing n x with
  | nil =>
    have e : y = x := by
      funext j
      have := congrFun tr.output j
      simp [intVec,addEffect,wordEffect] at this; omega
    subst y; exact h
  | @cons p s a r u e _ ih =>
    cases tr with
    | cons _ tr =>
      let z : Vec d := fun j => (addEffect (intVec x) a j).toNat
      have eq : intVec z = addEffect (intVec x) a :=
        funext fun j => Int.toNat_of_nonneg (tr.start_nonneg j)
      rw [← eq] at tr
      have step := short_step (weaken l e) h eq
      exact small_up (ih tr step (by omega)) (by simp; omega)
end AckermannBVASS.Inventory
