import AckermannBVASS.ReverseWalks
import AckermannBVASS.OrdinaryCycles

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

structure EndpointPump (E : Q → Q → Effect d → Prop) (p o : Q) (x u : Vec d) where
  station : Q
  atStation : Vec d
  first : List (Effect d)
  pump : List (Effect d)
  last : List (Effect d)
  reachStation : EffectWalk E p station first
  startTrace : Trace (intVec x) first (intVec atStation)
  pumpingCycle : EffectWalk E station station pump
  leaveStation : EffectWalk E station o last
  funded : ∀ j, u j = 0 → wordMagnitude pump ≤ atStation j
  growth : ∀ j, u j = 0 → 0 < wordEffect pump j

theorem EndpointPump.run {E : Q → Q → Effect d → Prop} {p o : Q} {x u : Vec d}
    (P : EndpointPump E p o x u) (B : Nat) :
    ∃ w, EffectWalk E p o w ∧ ∃ N : Nat, ∀ n ≥ N, ∃ y : Vec d,
      Trace (intVec (add x (nsmul n u))) w (intVec y) ∧ ∀ j, B ≤ y j :=
  endpoint_pump_fixed P.reachStation P.startTrace P.pumpingCycle P.leaveStation P.funded P.growth B

def endpointDelta (x y : Vec d) (left revRight : List (Effect d)) : Effect d :=
  fun j => (y j : Int)-(x j : Int)+wordEffect revRight j-wordEffect left j

theorem endpointDelta_in_lattice {E : Q → Q → Effect d → Prop} {p q o : Q}
    {H : Fin k → Effect d} {x y : Vec d} {left revRight ret : List (Effect d)}
    (l : EffectWalk E p o left) (r : EffectWalk (reverseEdges E) q o revRight)
    (returnToP : EffectWalk E q p ret)
    (span : ∀ w, EffectWalk E p p w → IntegerEffectSpan H (wordEffect w))
    (residue : IntegerEffectSpan H (fun j => (y j : Int)-(x j : Int)+wordEffect ret j)) :
    InEffectLattice H (endpointDelta x y left revRight) := by
  have cycle := (l.append r.unreverse_walk).append returnToP
  have large := span _ cycle
  have eq : endpointDelta x y left revRight =
      addEffect (fun j => (y j : Int)-(x j : Int)+wordEffect ret j)
        (negEffect (wordEffect (left++reverseWord revRight++ret))) := by
    rw [wordEffect_append,wordEffect_append,wordEffect_reverseWord]
    funext j
    simp only [endpointDelta,addEffect,negEffect]
    omega
  rw [eq]
  exact (residue.add large.neg).to_signed

/-- The positive case of the two-endpoint construction, after providing the
    endpoint pumps and the cycle bank for the difference direction. -/
theorem two_ended_path_tail {E : Q → Q → Effect d → Prop} {p q o : Q}
    {H : Fin k → Effect d} {x y u v : Vec d}
    (left : EndpointPump E p o x u) (right : EndpointPump (reverseEdges E) q o y v)
    {ret : List (Effect d)} (returnToP : EffectWalk E q p ret)
    (span : ∀ w, EffectWalk E p p w → IntegerEffectSpan H (wordEffect w))
    (residue : IntegerEffectSpan H (fun j => (y j : Int)-(x j : Int)+wordEffect ret j))
    (bank : CycleBank E o H (fun j => (v j : Int)-(u j : Int)))
    (dir : InEffectLattice H (fun j => (v j : Int)-(u j : Int))) (B : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∃ hi : Vec d,
      Executes E p o (add x (nsmul n u)) hi ∧ (∀ j, B ≤ hi j) ∧
      Executes E o q hi (add y (nsmul n v)) := by
  let K := max B bank.buffer
  obtain ⟨a,aw,Na,runA⟩ := left.run K
  obtain ⟨b,bw,Nb,runB⟩ := right.run K
  let delta := endpointDelta x y a b
  have ok : InEffectLattice H delta := endpointDelta_in_lattice aw bw returnToP span residue
  obtain ⟨Nc,runC⟩ := bank.execute_tail dir delta ok
  refine ⟨max (max Na Nb) Nc,fun n nn => ?_⟩
  obtain ⟨hi,traceA,highA⟩ := runA n (Nat.le_trans (Nat.le_max_left ..) (Nat.le_trans (Nat.le_max_left ..) nn))
  obtain ⟨hi',traceB,highB⟩ := runB n (Nat.le_trans (Nat.le_max_right ..) (Nat.le_trans (Nat.le_max_left ..) nn))
  have ends : intVec hi' = addEffect (intVec hi) (addEffect delta
      (scaleEffect n (fun j => (v j : Int)-(u j : Int)))) := by
    funext j
    have aeq := congrFun traceA.output j
    have beq := congrFun traceB.output j
    simp only [intVec,add,addEffect,nsmul,Int.natCast_add,Int.natCast_mul] at aeq beq
    simp only [intVec,addEffect,delta,endpointDelta,scaleEffect,Int.mul_sub]
    omega
  have goes := runC n (Nat.le_trans (Nat.le_max_right ..) nn) hi hi'
    (fun j => Nat.le_trans (Nat.le_max_right ..) (highA j))
    (fun j => Nat.le_trans (Nat.le_max_right ..) (highB j)) ends
  have reversePath : Executes (reverseEdges E) q o (add y (nsmul n v)) hi' := ⟨b,bw,traceB⟩
  exact ⟨hi,⟨a,aw,traceA⟩,fun j => Nat.le_trans (Nat.le_max_left ..) (highA j),
    goes.append reversePath.unreverse_run⟩

end AckermannBVASS
