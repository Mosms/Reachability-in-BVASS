import PathGrade

namespace AckermannBVASS.Joint
open Eliminate

theorem joinPaths {Q : Type} {E : Q → Q → Effect d → Prop} {p q o : Q}
    {H : Fin k → Effect d} {x y u v : Vec d}
    (left : Access E p o x u) (right : Access (reverseEdges E) q o y v)
    {ret : List (Effect d)} (returnToP : EffectWalk E q p ret)
    (span : ∀ w, EffectWalk E p p w → IntegerEffectSpan H (wordEffect w))
    (residue : IntegerEffectSpan H (fun j => (y j : Int)-(x j : Int)+wordEffect ret j))
    (bank : CycleBank E o H (fun j => (v j : Int)-(u j : Int)))
    (dir : InEffectLattice H (fun j => (v j : Int)-(u j : Int))) (B : Nat) :
    ∃ N : Nat, ∀ n ≥ N, ∃ hi : Vec d,
      Executes E p o (add x (nsmul n u)) hi ∧ (∀ j, B ≤ hi j) ∧
      Executes E o q hi (add y (nsmul n v)) := by
  let K := max B bank.buffer
  obtain ⟨a,aw,Na,runA⟩ := left K
  obtain ⟨b,bw,Nb,runB⟩ := right K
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


variable {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
  {L : LinearChart n} {ret : List (Effect d)}

structure Open (V : OrdinaryVASS d) (p q : Fin V.states) (i j : Fin d → Fin n)
    (L : LinearChart n) (ret : List (Effect d)) : Prop where
  strong : Strong V
  back : EffectWalk V.edge q p ret
  ins : Inside V.generators i j (wordEffect ret) L
  forward : Unbounded V p i L
  reverse : Unbounded V.reversed q j L
  strict : Strict V.generators (delta i j (periodSum L.2))

theorem openPath (good : Open V p q i j L ret) (hx : L.holds x) (dir : PositiveDirection L.2 w)
    (B : Nat) : ∃ N : Nat, ∀ k ≥ N, ∃ z : Vec d,
      Executes V.edge p p (add (project i x) (nsmul k (project i w))) z ∧ (∀ j, B ≤ z j) ∧
      Executes V.edge p q z (add (project j x) (nsmul k (project j w))) := by
  have a := access good.strong good.forward p hx dir
  have b := access (backwards good.strong) good.reverse p hx dir
  have eq : V.reversed.edge = reverseEdges V.edge :=
    funext fun i => funext fun j => funext fun a => propext (V.reversed_edge i j a)
  rw [eq] at b
  have strict := direction good.ins good.strict dir
  obtain ⟨bank⟩ := CycleBank.exists_of_tail (tail good.strong strict p)
  obtain ⟨u,_,e⟩ := good.ins x hx
  exact joinPaths a b good.back (V.closed_span p) ⟨u,e⟩ bank strict.1.to_signed B

theorem eventually (ok : Rank V r) (good : Open V p q i j L ret) :
    (atom V ok p q i j).check.Eventual L := by
  intro x w hx hw
  obtain ⟨a,ha,rfl⟩ := (linear_project_iff ..).mp hx
  obtain ⟨v,hv,rfl⟩ := (positiveDirection_project_iff ..).mp hw
  obtain ⟨N,f⟩ := openPath good ha hv 0
  refine ⟨N,fun k le => ?_⟩
  obtain ⟨z,a,_,b⟩ := f k le
  exact V.path_executes_iff.mpr (a.append b)

end AckermannBVASS.Joint
