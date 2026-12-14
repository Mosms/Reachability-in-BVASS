import ShortAccess
namespace AckermannBVASS.Joint
open PlaneRank UnaryPrune Eliminate

def overhead (V : OrdinaryVASS d) (B : Nat) :=
  reachSize V B * W V + reachSize V.reversed B * W V.reversed

def startAt {V : OrdinaryVASS d} {p : Fin V.states}
    {w : Effect d} (b : CycleBank V.edge p V.generators w) (n : Nat) :=
  reachCost V b.buffer + reachCost V.reversed b.buffer +
    b.threshold (d * (n + overhead V b.buffer))

def pathCost {V : OrdinaryVASS d} {p : Fin V.states}
    {w : Effect d} (b : CycleBank V.edge p V.generators w) (k : Nat) :=
  reachSize V b.buffer + b.cost k + reachSize V.reversed b.buffer

variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

theorem split_bridge (good : Open V p q i j L ret)
    (b : CycleBank V.edge p V.generators (delta i j (periodSum L.2))) (k M : Nat)
    (large : b.buffer ≤ M) (le : reachCost V M + reachCost V.reversed M +
      b.threshold (d * (norm L.1 + overhead V M)) ≤ k) :
    ∃ z, (∀ j, M ≤ z j) ∧ Short.Run V.edge p p (project i (along L k)) z (reachSize V M) ∧
      Short.Run V.edge p q z (project j (along L k)) (b.cost k + reachSize V.reversed M) := by
  obtain ⟨u,l,g,f⟩ := short_access good.strong good.forward p M
  obtain ⟨v,m,h,a⟩ := short_access (backwards good.strong) good.reverse p M
  have left := Nat.le_trans (mass_le g) (Nat.mul_le_mul_right _ l)
  have right := Nat.le_trans (mass_le h) (Nat.mul_le_mul_right _ m)
  have rev : V.reversed.edge = reverseEdges V.edge :=
    funext fun i => funext fun j => funext fun a => propext (V.reversed_edge i j a)
  rw [rev] at h
  let x := project i L.1
  let y := project j L.1
  let D := endpointDelta x y u v
  have mag : edgeMagnitude D ≤ d * (norm L.1 + overhead V M) := by
    apply edge_upper
    intro s
    have hx : x s ≤ norm L.1 := norm_covers L.1 (i s)
    have hy : y s ≤ norm L.1 := norm_covers L.1 (j s)
    have lu := wordEffect_abs_le u s
    have lv := wordEffect_abs_le v s
    unfold D endpointDelta overhead; omega
  obtain ⟨z,_,e⟩ := good.ins _ (Dimension.basePoint L)
  have residue : IntegerEffectSpan V.generators
      (fun t => (y t : Int)-(x t : Int)+wordEffect ret t) := ⟨z,e⟩
  have lat := endpointDelta_in_lattice g h good.back (V.closed_span p) residue
  obtain ⟨s,t,hx⟩ := f k (by omega)
  obtain ⟨r,t',hy⟩ := a k (by omega)
  have ends : intVec r = addEffect (intVec s)
      (addEffect D (scaleEffect k (delta i j (periodSum L.2)))) := by
    funext z
    have ueq := congrFun t.output z
    have veq := congrFun t'.output z
    simp only [intVec,addEffect,along,project,add,nsmul,Int.natCast_add,Int.natCast_mul] at ueq veq
    simp only [intVec,addEffect,D,endpointDelta,scaleEffect,delta,x,y,project,Int.mul_sub]
    omega
  obtain ⟨w,len,mid,tr⟩ := b.short_tail good.strict.1.to_signed D lat mag k (by omega) s r
    (fun j => Nat.le_trans large (hx j)) (fun j => Nat.le_trans large (hy j)) ends
  refine ⟨s,hx,⟨u,l,g,t⟩,w++reverseWord v,?_,mid.append h.unreverse_walk,tr.append t'.reverse_trace⟩
  simp only [List.length_append,reverseWord,List.length_map,List.length_reverse]
  omega

theorem short_bridge (good : Open V p q i j L ret)
    (b : CycleBank V.edge p V.generators (delta i j (periodSum L.2))) (k : Nat)
    (le : startAt b (norm L.1) ≤ k) :
    Short.Run V.edge p q (project i (along L k)) (project j (along L k)) (pathCost b k) := by
  obtain ⟨_,_,⟨u,l,g,t⟩,v,m,h,r⟩ := split_bridge good b k b.buffer (Nat.le_refl _) le
  refine ⟨u++v,?_,g.append h,t.append r⟩
  rw [List.length_append]
  unfold pathCost; omega
end AckermannBVASS.Joint
