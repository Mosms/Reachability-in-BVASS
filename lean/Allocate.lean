import Funding
namespace AckermannBVASS.Joint
private theorem sum_path_input {E : Q → Q → Effect d → Prop} {p q : Q}
    {x u y v : Vec d} {kept : List (Effect d)} {ports : List Q}
    (ps : List (BatchPath E p q (add x u) (add y v) kept ports)) :
    add (add x (nsmul ps.length u)) (sumList (ps.map (fun p => p.groupRow.input))) =
      combineAt x (ps.map BatchPath.source) := by
  have split (j : Fin d) :
      ps.length*(u j) + sumList (ps.map (fun p => p.groupRow.input)) j =
      sumList ((ps.map BatchPath.source).map (fun v => subtract v x)) j := by
    induction ps with
    | nil => simp [sumList]
    | cons a xs ih =>
      have dom := a.aboveInput j
      simp only [List.length_cons,List.map_cons,sumList_cons,Nat.add_mul,Nat.one_mul,add,
        BatchPath.groupRow,subtract] at ih dom ⊢
      omega
  funext j
  simp only [add,nsmul,combineAt,Nat.add_assoc]
  rw [split j]

private theorem sum_path_output {E : Q → Q → Effect d → Prop} {p q : Q}
    {x u y v : Vec d} {kept : List (Effect d)} {ports : List Q}
    (ps : List (BatchPath E p q (add x u) (add y v) kept ports)) :
    add (add y (nsmul ps.length v)) (sumList (ps.map (fun p => p.groupRow.output))) =
      combineAt y (ps.map BatchPath.target) := by
  have split (j : Fin d) :
      ps.length*(v j) + sumList (ps.map (fun p => p.groupRow.output)) j =
      sumList ((ps.map BatchPath.target).map (fun v => subtract v y)) j := by
    induction ps with
    | nil => simp [sumList]
    | cons a xs ih =>
      have dom := a.aboveOutput j
      simp only [List.length_cons,List.map_cons,sumList_cons,Nat.add_mul,Nat.one_mul,add,
        BatchPath.groupRow,subtract] at ih dom ⊢
      omega
  funext j
  simp only [add,nsmul,combineAt,Nat.add_assoc]
  rw [split j]

private theorem sum_zero_excess (rows : List (GroupRow d))
    (all : ∀ r ∈ rows, r.excess = zero d) :
    sumList (rows.map GroupRow.excess) = zero d := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    rw [List.map_cons,sumList_cons,all r (by simp),ih (fun r hr => all r (by simp [hr]))]
    funext j
    simp [add,zero]

def allocate {V : OrdinaryVASS d} {p q : Fin V.states}
    (tx ty u v : Vec d) (kept : List (Effect d)) (ports : List (Fin V.states))
    (visits : List (PortVisit V.edge p)) (matchPorts : visits.map PortVisit.state = ports)
    (tails : TailEffect V.edge p V.generators (pathReserve (add tx u) (add ty v) kept))
    (loopTail : TailEffect V.edge p V.generators (gain u v))
    (bridge : ∀ B : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ z : Vec d,
      Executes V.edge p p (add tx (nsmul n u)) z ∧ (∀ j, B ≤ z j) ∧
      Executes V.edge p q z (add ty (nsmul n v))) :
    {m : Nat // 0 < m ∧
      ∀ ps : List (BatchPath V.edge p q (add tx u) (add ty v) kept ports),
        0 < ps.length → m ∣ ps.length →
        Executes V.edge p q (combineAt tx (ps.map BatchPath.source)) (combineAt ty (ps.map BatchPath.target))} := by
  let eta := pathReserve (add tx u) (add ty v) kept
  let A := pathBatchBuffer (add tx u) kept
  let F := funded visits eta (fun _ => 0) A 0 (fun r => r.excess = zero d) tails ⟨fun _ => 0,weightedEffect_zero _⟩
    (V.closed_span p _ (PortVisit.connectorWord_closed visits)) (fun rows _ actual => by
      have zeroSum := sum_zero_excess rows (fun r hr => (actual r hr).2)
      refine ⟨[],.nil,?_,?_⟩
      · intro a b eq j
        have eqA := (List.append_eq_nil_iff.mp eq.symm).1
        subst a
        simp [wordEffect]
      · rw [zeroSum]
        funext j
        simp [wordEffect,addEffect,intVec,zero])
  let m := F.val.1
  let B := F.val.2
  have run := F.property.2
  let C := pay V p loopTail (b := fun _ => 0) ⟨[],by funext j; simp [wordEffect]⟩
  let A' := findCrossing (m*C.count) (B + wordMagnitude C.word)
    (Nat.mul_pos F.property.1 C.pos) (bridge _)
  refine ⟨A'.size,A'.pos,fun ps nonempty mult => ?_⟩
  obtain ⟨z,a,hb,c⟩ := across C A' ps.length nonempty mult
  let rows := ps.map (fun p => p.groupRow)
  have divisible : m ∣ rows.length := by
    simpa [rows] using (Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right m C.count) A'.divides) mult)
  have approved : ∀ r ∈ rows, GroupRow.good visits eta A r ∧ r.excess = zero d := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨p.groupRow_good visits matchPorts,rfl⟩
  have group := run rows divisible approved z hb
  have full := (a.translate (sumList (rows.map GroupRow.input))).append
    ((show Executes V.edge p p (add z (sumList (rows.map GroupRow.input)))
        (add z (sumList (rows.map GroupRow.output))) from group).append
      (c.translate (sumList (rows.map GroupRow.output))))
  have inputEq : add (add tx (nsmul ps.length u)) (sumList (rows.map GroupRow.input)) =
      combineAt tx (ps.map BatchPath.source) := by
    simpa only [rows,List.map_map,Function.comp_def] using sum_path_input ps
  have outputEq : add (add ty (nsmul ps.length v)) (sumList (rows.map GroupRow.output)) =
      combineAt ty (ps.map BatchPath.target) := by
    simpa only [rows,List.map_map,Function.comp_def] using sum_path_output ps
  rwa [inputEq,outputEq] at full
end AckermannBVASS.Joint
