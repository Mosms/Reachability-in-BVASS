import AckermannBVASS.BoundedCoordinates

namespace AckermannBVASS

variable {Q : Type u}

def skipCoordinate (j : Fin (d+1)) (i : Fin d) : Fin (d+1) :=
  if i.val < j.val then ⟨i.val,by omega⟩ else ⟨i.val+1,by omega⟩

theorem skipCoordinate_ne (j : Fin (d+1)) (i : Fin d) : skipCoordinate j i ≠ j := by
  intro eq
  have value := congrArg Fin.val eq
  unfold skipCoordinate at value
  split at value <;> simp only at value <;> omega

def unskipCoordinate (j i : Fin (d+1)) (ne : i ≠ j) : Fin d :=
  if h : i.val < j.val then ⟨i.val,by have := j.isLt; omega⟩ else
    ⟨i.val-1, by
      have different : i.val ≠ j.val := fun h => ne (Fin.ext h)
      have := i.isLt
      omega⟩

theorem unskip_skip (j : Fin (d+1)) (i : Fin d) :
    unskipCoordinate j (skipCoordinate j i) (skipCoordinate_ne j i) = i := by
  apply Fin.ext
  unfold skipCoordinate
  split
  · rename_i a
    simp [unskipCoordinate,a]
  · rename_i a
    have ge : ¬ i.val+1 < j.val := by omega
    simp [unskipCoordinate,ge]

theorem skip_unskip (j i : Fin (d+1)) (ne : i ≠ j) :
    skipCoordinate j (unskipCoordinate j i ne) = i := by
  apply Fin.ext
  unfold unskipCoordinate
  split
  · rename_i a
    simp [skipCoordinate,a]
  · rename_i a
    have different : i.val ≠ j.val := fun h => ne (Fin.ext h)
    have ge : ¬ i.val-1 < j.val := by omega
    simp [skipCoordinate,ge]
    omega

def dropCoordinate (j : Fin (d+1)) (x : Fin (d+1) → α) : Fin d → α :=
  fun i => x (skipCoordinate j i)

def insertCoordinate (j : Fin (d+1)) (v : α) (x : Fin d → α) : Fin (d+1) → α :=
  fun i => if h : i = j then v else x (unskipCoordinate j i h)

@[simp] theorem insertCoordinate_at (j : Fin (d+1)) (v : α) (x : Fin d → α) :
    insertCoordinate j v x j = v := by simp [insertCoordinate]

@[simp] theorem insertCoordinate_other (j : Fin (d+1)) (v : α) (x : Fin d → α) (i : Fin d) :
    insertCoordinate j v x (skipCoordinate j i) = x i := by
  simp [insertCoordinate,skipCoordinate_ne,unskip_skip]

theorem drop_insert (j : Fin (d+1)) (v : α) (x : Fin d → α) :
    dropCoordinate j (insertCoordinate j v x) = x := by
  funext i
  simp [dropCoordinate]

theorem insert_drop (j : Fin (d+1)) (x : Fin (d+1) → α) :
    insertCoordinate j (x j) (dropCoordinate j x) = x := by
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [insertCoordinate,h,dropCoordinate,skip_unskip]

/-- The removed counter becomes part of the finite control state. -/
def dropEdges (j : Fin (d+1)) (B : Nat) (E : Q → Q → Effect (d+1) → Prop)
    (p q : Q × Fin (B+1)) (v : Effect d) : Prop :=
  ∃ e, E p.1 q.1 e ∧ (q.2.val : Int) = (p.2.val : Int)+e j ∧ v = dropCoordinate j e

private theorem boundedCounter_tail {j : Fin (d+1)} {B : Nat} {x y : Vec (d+1)}
    {a : Effect (d+1)} {w : List (Effect (d+1))}
    (h : boundedCounter j B x (a::w)) (step : intVec y = addEffect (intVec x) a) :
    boundedCounter j B y w := by
  intro u v eq
  have old := h (a::u) v (by rw [eq];rfl)
  have new := congrFun step j
  rw [wordEffect_cons] at old
  simp only [intVec,addEffect] at new old
  omega

private theorem boundedCounter_initial {j : Fin d} {B : Nat} {x : Vec d} {w : List (Effect d)}
    (h : boundedCounter j B x w) : x j ≤ B := by
  have e := h [] w rfl
  simpa [wordEffect] using e

private theorem one_step_trace {x y : Vec d} {a : Effect d} (eq : intVec y = addEffect (intVec x) a) :
    Trace (intVec x) [a] (intVec y) := by
  apply Trace.cons (fun _ => Int.natCast_nonneg _)
  change Trace (addEffect (intVec x) a) [] (intVec y)
  rw [← eq]
  exact .nil (fun _ => Int.natCast_nonneg _)

theorem delete_coordinate {E : Q → Q → Effect (d+1) → Prop} (j : Fin (d+1)) (B : Nat)
    {p q : Q} {w : List (Effect (d+1))} (walk : EffectWalk E p q w)
    {x y : Vec (d+1)} (run : Trace (intVec x) w (intVec y)) (bound : boundedCounter j B x w)
    (hx : x j ≤ B) (hy : y j ≤ B) :
    Executes (dropEdges j B E) (p,⟨x j,by omega⟩) (q,⟨y j,by omega⟩)
      (dropCoordinate j x) (dropCoordinate j y) := by
  induction walk generalizing x y with
  | nil =>
    have eq' : intVec y = intVec x := by
      funext k
      simpa [wordEffect,addEffect] using congrFun run.output k
    have eq := intVec_injective eq'
    subst y
    exact ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
  | @cons p mid a q w edge _ ih =>
    cases run with
    | cons _ tail =>
      let v : Vec (d+1) := fun i => (addEffect (intVec x) a i).toNat
      have step : intVec v = addEffect (intVec x) a := by
        funext i
        exact Int.toNat_of_nonneg (tail.start_nonneg i)
      have vb := boundedCounter_tail bound step
      have hb := boundedCounter_initial vb
      have tailWalk := ih (step.symm ▸ tail) vb hb hy
      have guard : intVec (dropCoordinate j v) =
          addEffect (intVec (dropCoordinate j x)) (dropCoordinate j a) := by
        funext i
        exact congrFun step (skipCoordinate j i)
      have dropped : dropEdges j B E (p,⟨x j,by omega⟩) (mid,⟨v j,by omega⟩)
          (dropCoordinate j a) := ⟨a,edge,congrFun step j,rfl⟩
      exact (show Executes (dropEdges j B E) (p,⟨x j,by omega⟩)
          (mid,⟨v j,by omega⟩) (dropCoordinate j x) (dropCoordinate j v) from
        ⟨_,.cons dropped .nil,one_step_trace guard⟩).append tailWalk

theorem restore_coordinate {E : Q → Q → Effect (d+1) → Prop} (j : Fin (d+1)) (B : Nat)
    {p q : Q × Fin (B+1)} {x y : Vec d}
    (h : Executes (dropEdges j B E) p q x y) :
    ∃ w, EffectWalk E p.1 q.1 w ∧
      Trace (intVec (insertCoordinate j p.2.val x)) w (intVec (insertCoordinate j q.2.val y)) ∧
      boundedCounter j B (insertCoordinate j p.2.val x) w := by
  obtain ⟨w,walk,run⟩ := h
  induction walk generalizing x y with
  | @nil p =>
    have eq' : intVec y = intVec x := by
      funext i
      simpa [wordEffect,addEffect] using congrFun run.output i
    have eq := intVec_injective eq'
    subst y
    refine ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _),fun u v h => ?_⟩
    have hu := (List.append_eq_nil_iff.mp h.symm).1
    subst u
    have bounded : p.2.val ≤ B := by have := p.2.isLt; omega
    simpa [wordEffect] using Int.ofNat_le.mpr bounded
  | @cons p mid e q w edge _ ih =>
    obtain ⟨a,orig,stored,projection⟩ := edge
    cases run with
    | cons _ tail =>
      let v : Vec d := fun i => (addEffect (intVec x) e i).toNat
      have ev : intVec v = addEffect (intVec x) e := by
        funext i
        exact Int.toNat_of_nonneg (tail.start_nonneg i)
      obtain ⟨original,wr,tr,bounded⟩ := ih (ev.symm ▸ tail)
      have liftedStep : intVec (insertCoordinate j mid.2.val v) =
          addEffect (intVec (insertCoordinate j p.2.val x)) a := by
        funext i
        by_cases eq : i = j
        · subst i
          simpa [intVec,addEffect] using stored
        · let k := unskipCoordinate j i eq
          have atK := congrFun ev k
          have same : skipCoordinate j k = i := skip_unskip j i eq
          rw [← same]
          simp only [intVec,addEffect,insertCoordinate_other] at atK ⊢
          simpa [projection,dropCoordinate] using atK
      have hx : (insertCoordinate j p.2.val x) j ≤ B := by
        rw [insertCoordinate_at]
        have := p.2.isLt
        omega
      exact ⟨a::original,.cons orig wr,(one_step_trace liftedStep).append tr,
        boundedCounter.cons j B _ _ _ liftedStep hx bounded⟩

end AckermannBVASS
