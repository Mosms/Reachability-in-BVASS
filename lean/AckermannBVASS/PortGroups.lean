import AckermannBVASS.Interleaving
import AckermannBVASS.CycleInventory

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

structure PortVisit (E : Q → Q → Effect d → Prop) (o : Q) where
  state : Q
  there : List (Effect d)
  back : List (Effect d)
  outbound : EffectWalk E o state there
  inbound : EffectWalk E state o back

structure GroupRow (d : Nat) where
  input : Vec d
  output : Vec d
  excess : Vec d
  columns : List (List (Effect d))

namespace PortVisit

variable {E : Q → Q → Effect d → Prop} {o : Q}

def accommodates (ports : List (PortVisit E o)) (cols : List (List (Effect d))) : Prop :=
  Pointwise (fun p w => EffectWalk E p.state p.state w) ports cols

theorem accommodates.length {ports : List (PortVisit E o)} {cols : List (List (Effect d))}
    (h : accommodates ports cols) : cols.length = ports.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem accommodates.empty (ports : List (PortVisit E o)) :
    accommodates ports (List.replicate ports.length []) := by
  induction ports with
  | nil => exact .nil
  | cons a as ih => exact .cons .nil ih

theorem accommodates.merge {ports : List (PortVisit E o)} {cols more : List (List (Effect d))}
    (a : accommodates ports cols) (b : accommodates ports more) :
    accommodates ports (mergeAtPorts cols more) := by
  induction a generalizing more with
  | nil => cases b; exact .nil
  | cons e _ ih =>
    cases b with
    | cons f tail => exact .cons (e.append f) (ih tail)

def connectorWord (ports : List (PortVisit E o)) : List (Effect d) :=
  ports.flatMap (fun p => p.there++p.back)

theorem connectorWord_closed (ports : List (PortVisit E o)) :
    EffectWalk E o o (connectorWord ports) := by
  induction ports with
  | nil => exact .nil
  | cons a as ih => exact (a.outbound.append a.inbound).append ih

def visitWord (ports : List (PortVisit E o)) (cols : List (List (Effect d))) : List (Effect d) :=
  (List.zipWith (fun p c => p.there++c++p.back) ports cols).flatten

theorem visitWord_walk {ports : List (PortVisit E o)} {cols : List (List (Effect d))}
    (h : accommodates ports cols) : EffectWalk E o o (visitWord ports cols) := by
  induction h with
  | nil => exact .nil
  | @cons p c ps cs hw _ ih => exact ((p.outbound.append hw).append p.inbound).append ih

theorem visitWord_inOrder {ports : List (PortVisit E o)} {cols : List (List (Effect d))}
    (h : accommodates ports cols) :
    InOrderMerge (connectorWord ports) cols.flatten (visitWord ports cols) := by
  induction h with
  | nil => exact .nil
  | @cons p c ps cs _ _ ih =>
    have head := (InOrderMerge.ordered p.there c).append (InOrderMerge.ordered p.back [])
    have head' : InOrderMerge (p.there++p.back) c (p.there++c++p.back) := by
      simpa using head
    exact head'.append ih

end PortVisit

def collectColumns (k : Nat) (rows : List (GroupRow d)) : List (List (Effect d)) :=
  rows.foldr (fun r rest => mergeAtPorts r.columns rest) (List.replicate k [])

theorem collectColumns_accommodates {E : Q → Q → Effect d → Prop} {o : Q}
    (ports : List (PortVisit E o)) (rows : List (GroupRow d))
    (each : ∀ r ∈ rows, PortVisit.accommodates ports r.columns) :
    PortVisit.accommodates ports (collectColumns ports.length rows) := by
  induction rows with
  | nil => exact PortVisit.accommodates.empty ports
  | cons a rows ih =>
    exact (each a (by simp)).merge (ih (fun r hr => each r (by simp [hr])))

def sumEffects (es : List (Effect d)) : Effect d := wordEffect es

def GroupRow.entry (A : Nat) (row : GroupRow d) : Effect d :=
  fun j => (A : Int) + (row.input j : Int) + (row.excess j : Int)

def GroupRow.exit (A : Nat) (row : GroupRow d) : Effect d :=
  addEffect (row.entry A) (wordEffect row.columns.flatten)

/-- In the column-by-column execution, each row retains its own buffer. -/
theorem trace_collected_ports {E : Q → Q → Effect d → Prop} {o : Q}
    (ports : List (PortVisit E o)) (rows : List (GroupRow d)) (A : Nat)
    (each : ∀ r ∈ rows, PortVisit.accommodates ports r.columns)
    (safe : ∀ r ∈ rows, prefixSafe (r.entry A) r.columns.flatten) :
    Trace (sumEffects (rows.map (GroupRow.entry A))) (collectColumns ports.length rows).flatten
      (sumEffects (rows.map (GroupRow.exit A))) := by
  induction rows with
  | nil =>
    have e : (List.replicate ports.length ([] : List (Effect d))).flatten = [] := by simp
    change Trace (wordEffect []) (List.replicate ports.length []).flatten (wordEffect [])
    rw [e]
    exact .nil (fun _ => Int.le_refl _)
  | cons a rs ih =>
    have tailCols := collectColumns_accommodates ports rs (fun r hr => each r (by simp [hr]))
    have eqLen : a.columns.length = (collectColumns ports.length rs).length :=
      (each a (by simp)).length.trans tailCols.length.symm
    have tail := ih (fun r hr => each r (by simp [hr])) (fun r hr => safe r (by simp [hr]))
    have first : Trace (a.entry A) a.columns.flatten (a.exit A) :=
      Trace.of_prefixSafe (safe a (by simp))
    have h := (mergeAtPorts_inOrder a.columns (collectColumns ports.length rs) eqLen).trace first tail
    simpa [sumEffects,wordEffect_cons,collectColumns] using h

theorem collected_ports_effect {E : Q → Q → Effect d → Prop} {o : Q}
    (ports : List (PortVisit E o)) (rows : List (GroupRow d))
    (each : ∀ r ∈ rows, PortVisit.accommodates ports r.columns) :
    wordEffect (collectColumns ports.length rows).flatten =
      sumEffects (rows.map (fun r => wordEffect r.columns.flatten)) := by
  induction rows with
  | nil =>
    change wordEffect (List.replicate ports.length []).flatten = wordEffect []
    simp
  | cons a rs ih =>
    have tailCols := collectColumns_accommodates ports rs (fun r hr => each r (by simp [hr]))
    have eqLen : a.columns.length = (collectColumns ports.length rs).length :=
      (each a (by simp)).length.trans tailCols.length.symm
    have h := (mergeAtPorts_inOrder a.columns (collectColumns ports.length rs) eqLen).effect
    rw [ih (fun r hr => each r (by simp [hr]))] at h
    simpa [sumEffects,wordEffect_cons,collectColumns] using h

def GroupRow.satisfies (row : GroupRow d) (eta : Effect d) : Prop :=
  ∀ j, (row.output j : Int) =
    (row.input j : Int) + eta j + (row.excess j : Int) + wordEffect row.columns.flatten j

private theorem sum_row_entries (rows : List (GroupRow d)) (A : Nat) (j : Fin d) :
    sumEffects (rows.map (GroupRow.entry A)) j =
      (rows.length : Int)*(A : Int) + (sumList (rows.map GroupRow.input) j : Int) +
        (sumList (rows.map GroupRow.excess) j : Int) := by
  induction rows with
  | nil => simp [sumEffects,wordEffect,sumList]
  | cons r rs ih =>
    simp only [List.map_cons, sumList_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    change wordEffect (r.entry A :: _) j = _
    rw [wordEffect_cons]
    simp only [GroupRow.entry,addEffect,AckermannBVASS.add,Int.natCast_add]
    change (A : Int)+(r.input j : Int)+(r.excess j : Int)+sumEffects _ j = _
    omega

private theorem sum_row_equations (rows : List (GroupRow d)) (eta : Effect d)
    (each : ∀ r ∈ rows, r.satisfies eta) (j : Fin d) :
    (sumList (rows.map GroupRow.output) j : Int) =
      (sumList (rows.map GroupRow.input) j : Int)+(rows.length : Int)*eta j +
      (sumList (rows.map GroupRow.excess) j : Int) +
      sumEffects (rows.map (fun r => wordEffect r.columns.flatten)) j := by
  induction rows with
  | nil => simp [sumEffects,wordEffect,sumList]
  | cons a rs ih =>
    have current := each a (by simp) j
    have rest := ih (fun r hr => each r (by simp [hr]))
    simp only [List.map_cons, sumList_cons,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul]
    unfold sumEffects at rest ⊢
    rw [wordEffect_cons]
    simp only [addEffect,AckermannBVASS.add,Int.natCast_add]
    omega

/-- A fixed payment followed by the group-specific deposit, then one visit
    per port. The hypotheses on the payment and deposit are precisely the
    independent effect and prefix conditions of Lemma 4.2. -/
theorem executes_port_group {E : Q → Q → Effect d → Prop} {o : Q}
    (ports : List (PortVisit E o)) (rows : List (GroupRow d))
    (eta offset : Effect d) (payment deposit : List (Effect d)) (A D : Nat)
    (payC : EffectWalk E o o payment) (depC : EffectWalk E o o deposit)
    (each : ∀ r ∈ rows, PortVisit.accommodates ports r.columns)
    (safe : ∀ r ∈ rows, prefixSafe (r.entry A) r.columns.flatten)
    (equation : ∀ r ∈ rows, r.satisfies eta)
    (depSafe : prefixSafe (fun _ => (D : Int)) deposit)
    (depEffect : wordEffect deposit = addEffect offset (intVec (sumList (rows.map GroupRow.excess))))
    (payEffect : ∀ j, wordEffect payment j + offset j + wordEffect (PortVisit.connectorWord ports) j =
      (rows.length : Int)*eta j)
    (z : Vec d) (startBound : ∀ j, wordMagnitude payment + D ≤ z j)
    (visitBound : ∀ j, (wordMagnitude (PortVisit.connectorWord ports) : Int) +
      (rows.length : Int)*(A : Int) ≤ (z j : Int) + wordEffect payment j + offset j) :
    Executes E o o (add z (sumList (rows.map GroupRow.input)))
      (add z (sumList (rows.map GroupRow.output))) := by
  let cols := collectColumns ports.length rows
  let conn := PortVisit.connectorWord ports
  let route := PortVisit.visitWord ports cols
  let x := intVec (add z (sumList (rows.map GroupRow.input)))
  let y := intVec (add z (sumList (rows.map GroupRow.output)))
  let afterPay := addEffect x (wordEffect payment)
  let afterDeposit := addEffect afterPay (wordEffect deposit)
  have first : Trace x payment afterPay :=
    trace_from_wordMagnitude _ _ (fun j => by
      have h := startBound j
      dsimp [x,intVec,add]
      omega)
  have payReady : ∀ j, (D : Int) ≤ afterPay j := by
    intro j
    have h := startBound j
    have hn := wordEffect_abs_le payment j
    have lower := Int.le_natAbs (a := -(wordEffect payment j))
    rw [Int.natAbs_neg] at lower
    dsimp [afterPay,x,intVec,add,addEffect]
    omega
  have depTrace : Trace afterPay deposit afterDeposit := by
    apply Trace.of_prefixSafe
    intro pre post eq j
    have low := depSafe pre post eq j
    change 0 ≤ (D : Int)+wordEffect pre j at low
    have ready := payReady j
    omega
  let a : Effect d := fun _ => (wordMagnitude conn : Int)
  have traceConn : Trace a conn (addEffect a (wordEffect conn)) :=
    trace_from_wordMagnitude conn a (fun _ => Int.le_refl _)
  have traceRows := trace_collected_ports ports rows A each safe
  have slots := collectColumns_accommodates ports rows each
  have ordered := PortVisit.visitWord_inOrder slots
  let routeStart := addEffect a (sumEffects (rows.map (GroupRow.entry A)))
  let routeEnd := addEffect (addEffect a (wordEffect conn)) (sumEffects (rows.map (GroupRow.exit A)))
  have routeTrace : Trace routeStart route routeEnd := ordered.trace traceConn traceRows
  let extra : Effect d := fun j => afterDeposit j-routeStart j
  have extraNonneg (j : Fin d) : 0 ≤ extra j := by
    have h := visitBound j
    have su := sum_row_entries rows A j
    have dep := congrFun depEffect j
    simp only [addEffect,intVec] at dep
    dsimp [extra,afterDeposit,routeStart,a,afterPay,x,intVec,add,addEffect,conn]
    omega
  have startEq : addEffect routeStart extra = afterDeposit := by
    funext j
    simp only [extra,addEffect]
    omega
  have fullRoute := routeTrace.translate extraNonneg
  rw [startEq] at fullRoute
  have finishEq : addEffect routeEnd extra = y := by
    have step := fullRoute.output
    have routeEffect := ordered.effect
    have slotsEffect := collected_ports_effect ports rows each
    have eqWord : wordEffect route = addEffect (wordEffect conn)
        (sumEffects (rows.map (fun r => wordEffect r.columns.flatten))) :=
      routeEffect.trans (congrArg (addEffect (wordEffect conn)) slotsEffect)
    rw [eqWord] at step
    funext j
    have w := congrFun step j
    have sum := sum_row_equations rows eta equation j
    have dep := congrFun depEffect j
    have pay := payEffect j
    simp only [addEffect,intVec,afterDeposit,afterPay,x,add,Int.natCast_add,conn] at dep w
    dsimp [y,intVec,add,addEffect]
    omega
  rw [finishEq] at fullRoute
  exact ⟨payment++deposit++route,
    (payC.append depC).append (PortVisit.visitWord_walk slots),
    (first.append depTrace).append fullRoute⟩

end AckermannBVASS
