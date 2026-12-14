import AckermannBVASS.Grouping
import AckermannBVASS.PathSkeleton
import AckermannBVASS.JointColours

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

structure BatchPath (E : Q → Q → Effect d → Prop) (p q : Q)
    (baselineInput baselineOutput : Vec d) (kept : List (Effect d)) (ports : List Q) where
  source : Vec d
  target : Vec d
  word : List (Effect d)
  gaps : List (List (Effect d))
  decomposition : GapPath E p q word kept ports gaps
  valid : Trace (intVec source) word (intVec target)
  aboveInput : dominates source baselineInput
  aboveOutput : dominates target baselineOutput

def pathReserve (baselineInput baselineOutput : Vec d) (kept : List (Effect d)) : Effect d :=
  fun j => wordEffect kept j+(baselineInput j : Int)-(baselineOutput j : Int)

def pathBatchBuffer (baselineInput : Vec d) (kept : List (Effect d)) : Nat :=
  edgeMagnitude (intVec baselineInput) + wordMagnitude kept

namespace BatchPath

variable {E : Q → Q → Effect d → Prop} {p q o : Q} {baselineInput baselineOutput : Vec d}
  {kept : List (Effect d)} {ports : List Q}

def groupRow (P : BatchPath E p q baselineInput baselineOutput kept ports) : GroupRow d :=
  ⟨subtract P.source baselineInput,subtract P.target baselineOutput,zero d,P.gaps⟩

private theorem match_visits (visits : List (PortVisit E o)) (gaps : List (List (Effect d)))
    (walk : Pointwise (fun p w => EffectWalk E p p w) (visits.map PortVisit.state) gaps) :
    PortVisit.accommodates visits gaps := by
  induction visits generalizing gaps with
  | nil =>
    cases walk
    exact .nil
  | cons v vs ih =>
    cases walk with
    | cons path tail => exact .cons path (ih _ tail)

theorem groupRow_good (P : BatchPath E p q baselineInput baselineOutput kept ports)
    (visits : List (PortVisit E o)) (matchPorts : visits.map PortVisit.state = ports) :
    GroupRow.good visits (pathReserve baselineInput baselineOutput kept)
      (pathBatchBuffer baselineInput kept) P.groupRow := by
  refine ⟨?_,?_,?_⟩
  · have eq := congrArg (fun ps => Pointwise (fun q w => EffectWalk E q q w) ps P.gaps) matchPorts
    exact match_visits visits P.gaps (eq.symm ▸ P.decomposition.gaps_at_ports)
  · intro stop remaining cut j
    have merged := P.decomposition.kept_and_gaps
    have cut' : P.gaps.flatten = stop++remaining := cut
    obtain ⟨retained,rest,pre,post,keptCut,wordCut,mergedPre,_⟩ :=
      merged.prefix_right stop remaining cut'
    have valid := P.valid.prefixSafe pre post wordCut j
    have split := congrFun mergedPre.effect j
    have magnitude := wordEffect_abs_le retained j
    have rlen : wordMagnitude retained ≤ wordMagnitude kept := by
      rw [keptCut,wordMagnitude_append]
      exact Nat.le_add_right ..
    have upper := Int.le_natAbs (a := wordEffect retained j)
    have bx := edge_abs_le (intVec baselineInput) j
    have h := P.aboveInput j
    simp only [intVec,Int.natAbs_natCast] at bx
    simp only [GroupRow.entry,groupRow,zero,subtract,pathBatchBuffer,Int.natCast_zero,
      Int.natCast_add,Int.add_zero]
    simp only [intVec,addEffect] at valid split
    omega
  · intro j
    have h₁ := P.aboveInput j
    have h₂ := P.aboveOutput j
    have ef := congrFun P.decomposition.kept_and_gaps.effect j
    have all := congrFun P.valid.output j
    simp only [intVec,addEffect] at ef all
    simp only [groupRow,pathReserve,zero,subtract,Int.natCast_zero,Int.add_zero]
    omega

end BatchPath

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

/-- The recombination of the paths in one fixed residual class in Lemma 5.2.
    The positive tail and the baseline bridge are supplied for this class. -/
theorem batch_fixed_residual {E : Q → Q → Effect d → Prop} {p q o : Q} {H : Fin k → Effect d}
    (tx ty u v : Vec d) (kept : List (Effect d)) (ports : List Q)
    (visits : List (PortVisit E o)) (matchPorts : visits.map PortVisit.state = ports)
    (tails : TailEffect E o H (pathReserve (add tx u) (add ty v) kept))
    (span : ∀ w, EffectWalk E o o w → IntegerEffectSpan H (wordEffect w))
    (bridge : ∀ B : Nat, ∃ N : Nat, ∀ n ≥ N, ∃ z : Vec d,
      Executes E p o (add tx (nsmul n u)) z ∧ (∀ j, B ≤ z j) ∧
      Executes E o q z (add ty (nsmul n v))) :
    ∃ m : Nat, 0 < m ∧
      ∀ ps : List (BatchPath E p q (add tx u) (add ty v) kept ports),
        0 < ps.length → m ∣ ps.length →
        Executes E p q (combineAt tx (ps.map BatchPath.source)) (combineAt ty (ps.map BatchPath.target)) := by
  let eta := pathReserve (add tx u) (add ty v) kept
  let A := pathBatchBuffer (add tx u) kept
  obtain ⟨m,B,positive,_,_,run⟩ := grouping_under_row_constraint visits eta (fun _ => 0) A 0 1
    (by decide) (fun r => r.excess = zero d) tails ⟨fun _ => 0,weightedEffect_zero _⟩
    (span _ (PortVisit.connectorWord_closed visits)) (fun rows _ _ actual => by
      have zeroSum := sum_zero_excess rows (fun r hr => (actual r hr).2)
      refine ⟨[],.nil,?_,?_⟩
      · intro a b eq j
        have eqA := (List.append_eq_nil_iff.mp eq.symm).1
        subst a
        simp [wordEffect]
      · rw [zeroSum]
        funext j
        simp [wordEffect,addEffect,intVec,zero])
  obtain ⟨N,bridges⟩ := bridge B
  let modulus := m*(N+1)
  have modulusPositive : 0 < modulus := Nat.mul_pos positive (Nat.zero_lt_succ _)
  refine ⟨modulus,modulusPositive,fun ps nonempty mult => ?_⟩
  have ge : N ≤ ps.length := by
    have prod : N+1 ≤ modulus := by
      have p := Nat.mul_le_mul_right (N+1) (show 1 ≤ m from positive)
      simpa [modulus] using p
    exact Nat.le_trans (Nat.le_of_succ_le prod) (Nat.le_of_dvd nonempty mult)
  obtain ⟨z,a,hb,c⟩ := bridges ps.length ge
  let rows := ps.map (fun p => p.groupRow)
  have divisible : m ∣ rows.length := by
    simpa [rows] using (Nat.dvd_trans (show m ∣ modulus from ⟨N+1,rfl⟩) mult)
  have approved : ∀ r ∈ rows, GroupRow.good visits eta A r ∧ r.excess = zero d := by
    intro r hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hr
    exact ⟨p.groupRow_good visits matchPorts,rfl⟩
  have group := run rows divisible approved z hb
  have full := (a.translate (sumList (rows.map GroupRow.input))).append
    ((show Executes E o o (add z (sumList (rows.map GroupRow.input)))
        (add z (sumList (rows.map GroupRow.output))) from group).append
      (c.translate (sumList (rows.map GroupRow.output))))
  have inputEq : add (add tx (nsmul ps.length u)) (sumList (rows.map GroupRow.input)) =
      combineAt tx (ps.map BatchPath.source) := by
    simpa only [rows,List.map_map,Function.comp_def] using sum_path_input ps
  have outputEq : add (add ty (nsmul ps.length v)) (sumList (rows.map GroupRow.output)) =
      combineAt ty (ps.map BatchPath.target) := by
    simpa only [rows,List.map_map,Function.comp_def] using sum_path_output ps
  rwa [inputEq,outputEq] at full

end AckermannBVASS
