import HighStart

namespace AckermannBVASS.Inventory
open Rank Rows Tail Siblings

variable {T : Table D d q} {H : Fin m → Effect d} {w a : Vec d} {p : Fin q}
    {sel : Fin n → Fin d} {b : Vec n}

theorem anchor (C : Cone sel T b H w) (pos : Pump.Positive H)
    (charge : coset T p H (intVec a)) (hit : Actual sel T b p (project sel a)) :
    ∃ K, ∀ k ≥ K, ∀ Z : Fin q → Vec d → Prop, (∀ r x, Height.small (system T) k r x → Z r x) →
      (∀ r x, Z r x → Reach (system T) r x) → Batch.Anchor (grammar (system T) Z) p a w := by
  obtain ⟨c⟩ := CycleBank.exists_of_tail (C.walks p)
  obtain ⟨K,hK⟩ := bank c
  obtain ⟨L,hL⟩ := suffix C hit
  obtain ⟨M,hM⟩ := highStart (C.cofinal p) pos (C.walks p)
  refine ⟨max K (max L M),?_⟩
  intro k hk Z small sound B
  obtain ⟨g⟩ := hK k (by omega)
  obtain ⟨x,u,high,path,tr⟩ := hL k (by omega) g.buffer
  obtain ⟨y,run,large⟩ := hM k (by omega) Z small (max B g.buffer)
  let delta := addEffect (addEffect (intVec a) (negEffect (intVec y))) (negEffect (wordEffect u))
  have full : EffectWalk (Tail.edge T) p p u := by
    apply admitWalk (T := T) (k := k) _ path
    rintro _ _ ⟨t,rt,vt,_⟩
    exact ⟨t,rt,vt⟩
  have lat : IntegerEffectSpan H delta :=
    (charge y (Rank.sound sound run)).add (C.cycles p u full).neg
  obtain ⟨N,hN⟩ := g.execute_tail C.lattice.to_signed delta lat.to_signed
  refine ⟨max N (limit (intVec a) u g.buffer),?_⟩
  intro i hi
  obtain ⟨l,t,big,_,out,mid,last⟩ := Tail.lift (a := intVec a) C.dir rfl tr high
    (Nat.le_trans (Nat.le_max_right ..) hi)
  have go : Executes (short T k) p p y l := by
    apply hN i (by omega) _ _ (fun j => Nat.le_trans (Nat.le_max_right ..) (large j)) big
    rw [mid]
    funext j
    simp only [delta,shift,addEffect,negEffect]
    omega
  have target : t = add a (nsmul i w) := by
    funext j
    have := congrFun out j
    simp only [shift,scaleEffect,intVec,addEffect,← Int.natCast_mul,add,nsmul] at this ⊢
    omega
  obtain ⟨v,hv,tv⟩ := go
  rw [← target]
  exact ⟨y,fun j => Nat.le_trans (Nat.le_max_left ..) (large j),run,
    v++u,admitWalk small (hv.append path),tv.append last⟩

end AckermannBVASS.Inventory
