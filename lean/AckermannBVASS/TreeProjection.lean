import AckermannBVASS.BoundedRunTable
import AckermannBVASS.FormulaComposition
import AckermannBVASS.CoordinateDeletion

namespace AckermannBVASS

def coordinateRow (j : Fin d) : Effect d := fun i => if i = j then 1 else 0

theorem affine_coordinateRow (j : Fin d) (b : Int) (x : Vec d) :
    affine (coordinateRow j) b x = b + (x j : Int) := by
  have one (js : List (Fin d)) (distinct : js.Nodup) :
      (js.map fun k => (coordinateRow j k)*(x k : Int)).sum = if j ∈ js then (x j : Int) else 0 := by
    induction js with
    | nil => simp
    | cons k ks ih =>
      rw [List.map_cons,List.sum_cons,ih (List.nodup_cons.mp distinct).2]
      by_cases eq : k = j
      · subst k
        simp [coordinateRow,(List.nodup_cons.mp distinct).1]
      · simp [coordinateRow,eq,Ne.symm eq]
  unfold affine
  have all := one (List.finRange d) (List.nodup_finRange d)
  have point : (List.finRange d).map (fun k => coordinateRow j k * (x k : Int)) =
      List.ofFn (fun k => coordinateRow j k * (x k : Int)) := by
    simp [List.finRange,List.map_ofFn,Function.comp_def]
  rw [← point]
  simpa using congrArg (b + ·) all

def PathFormula.coordinateSlice (F : PathFormula (d+1)) (j : Fin (d+1)) (c : Int) : PathFormula d :=
  (F.restrict (.equal (coordinateRow j) (-c))).projectFree (skipCoordinate j)

theorem PathFormula.coordinateSlice_correct (F : PathFormula (d+1)) (j : Fin (d+1))
    (c : Int) (x : Vec d) :
    (F.coordinateSlice j c).holds x ↔ 0 ≤ c ∧ F.holds (insertCoordinate j c.toNat x) := by
  unfold coordinateSlice
  rw [projectFree_correct]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨inside,eq⟩ := (restrict_correct _ _ _).mp h
    simp only [Presburger.holds,affine_coordinateRow] at eq
    have value : c.toNat = y j := by omega
    refine ⟨by omega,?_⟩
    change F.holds (insertCoordinate j c.toNat (dropCoordinate j y))
    rw [value,insert_drop]
    exact inside
  · rintro ⟨nonneg,h⟩
    let y := insertCoordinate j c.toNat x
    refine ⟨y,(restrict_correct _ _ _).mpr ⟨h,?_⟩,?_⟩
    · simp [Presburger.holds,affine_coordinateRow,y,Int.toNat_of_nonneg nonneg]
      omega
    · exact (drop_insert j c.toNat x).symm

theorem PathFormula.coordinateSlice_bounded {F : PathFormula (d+1)} (h : F.BoundedDimension D)
    (j : Fin (d+1)) (c : Int) : (F.coordinateSlice j c).BoundedDimension D :=
  PathFormula.projectFree_bounded (PathFormula.restrict_bounded h _) _

def Tree.Capped (j : Fin d) (B : Nat) (t : Tree d Q) : Prop :=
  match t with
  | .node _ _ x cs => x j ≤ B ∧ ∀ c ∈ cs, Capped j B c
termination_by sizeOf t
decreasing_by exact Tree.child_size_lt ‹_ ∈ _›

theorem Tree.Capped.root {j : Fin d} {t : Tree d Q} (h : t.Capped j B) : t.root.2 j ≤ B := by
  cases t
  rw [Tree.Capped] at h
  exact h.1

def capState (B n : Nat) : Fin (B+1) := ⟨n % (B+1),Nat.mod_lt _ (by omega)⟩

theorem capState_val {B n : Nat} (h : n ≤ B) : (capState B n).val = n :=
  Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)

def projectRule (j : Fin (d+1)) (r : LabelledRule Q (d+1)) (p : Fin (B+1))
    (cs : List (Fin (B+1))) : LabelledRule (Q × Fin (B+1)) d :=
  let val := (p.val : Int) - r.transition.update j - ((cs.map Fin.val).sum : Int)
  ⟨⟨r.transition.children.zip cs,dropCoordinate j r.transition.update,(r.transition.target,p)⟩,
    r.label.coordinateSlice j val⟩

def projectRules (j : Fin (d+1)) (B : Nat) (rs : List (LabelledRule Q (d+1))) :
    List (LabelledRule (Q × Fin (B+1)) d) :=
  rs.flatMap fun r => (List.finRange (B+1)).flatMap fun p =>
    (wordsOfLength (List.finRange (B+1)) r.transition.children.length).map (projectRule j r p)

theorem projectRules_dim {rs : List (LabelledRule Q (d+1))}
    (h : ∀ r ∈ rs, r.label.BoundedDimension D) (j : Fin (d+1)) (B : Nat) :
    ∀ r ∈ projectRules j B rs, r.label.BoundedDimension D := by
  intro r hr
  obtain ⟨s,hs,rem⟩ := List.mem_flatMap.mp hr
  obtain ⟨p,_,rem⟩ := List.mem_flatMap.mp rem
  obtain ⟨vs,_,rfl⟩ := List.mem_map.mp rem
  exact PathFormula.coordinateSlice_bounded (h s hs) _ _

theorem projectRules_mem {rs : List (LabelledRule Q (d+1))}
    {r : LabelledRule Q (d+1)} (hr : r ∈ rs) {j : Fin (d+1)}
    {p : Fin (B+1)} {cs : List (Fin (B+1))} (len : cs.length = r.transition.children.length) :
    projectRule j r p cs ∈ projectRules j B rs :=
  List.mem_flatMap.mpr ⟨r,hr,List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr
    ⟨cs,(wordsOfLength_correct ..).mpr ⟨len,fun _ _ => List.mem_finRange _⟩,rfl⟩⟩⟩

theorem labelledRule_witness {rs : List (LabelledRule Q d)} {τ : Transition Q d} {z : Vec d} :
    (∃ X, (τ,X) ∈ (labelledSystem rs).rules ∧ X z) ↔
      ∃ r ∈ rs, r.transition = τ ∧ r.label.holds z := by
  simp only [labelledSystem,List.mem_map]
  constructor
  · rintro ⟨X,⟨r,mem,eq⟩,label⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨r,mem,rfl,label⟩
  · rintro ⟨r,mem,rfl,label⟩
    exact ⟨_,⟨r,mem,rfl⟩,label⟩

theorem sumList_dropCoordinate (j : Fin (d+1)) (xs : List (Vec (d+1))) (i : Fin d) :
    sumList (xs.map (dropCoordinate j)) i = sumList xs (skipCoordinate j i) := by
  simp [sumList,dropCoordinate,List.map_map,Function.comp_def]

private theorem zip_map_pair (xs : List α) (f : α → β) (g : α → γ) :
    (xs.map f).zip (xs.map g) = xs.map (fun x => (f x,g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem Tree.project_capped {rs : List (LabelledRule Q (d+1))} (j : Fin (d+1)) (B : Nat)
    (t : Tree (d+1) Q) (valid : t.Valid (labelledSystem rs)) (cap : t.Capped j B) :
    ∃ u : Tree d (Q × Fin (B+1)), u.Valid (labelledSystem (projectRules j B rs)) ∧
      u.root = ((t.root.1,capState B (t.root.2 j)),dropCoordinate j t.root.2) := by
  cases t with
  | node τ z x ts =>
    rw [Tree.Valid] at valid
    rw [Tree.Capped] at cap
    obtain ⟨r,hr,eq,label⟩ := labelledRule_witness.mp valid.1
    subst τ
    have children : ∀ c ∈ ts, ∃ u : Tree d (Q × Fin (B+1)),
        u.Valid (labelledSystem (projectRules j B rs)) ∧
          u.root = ((c.root.1,capState B (c.root.2 j)),dropCoordinate j c.root.2) :=
      fun c hc => project_capped j B c (valid.2.2.2 c hc) (cap.2 c hc)
    obtain ⟨us,states,outputs,good⟩ := collect ts children
    let cs := ts.map (fun c => capState B (c.root.2 j))
    let p := capState B (x j)
    let red := projectRule j r p cs
    have arity := congrArg List.length valid.2.1
    rw [List.length_map] at arity
    have len : cs.length = r.transition.children.length := by simpa [cs] using arity
    have hr' : red ∈ projectRules j B rs := projectRules_mem hr len
    have slotSum : (cs.map Fin.val).sum = sumList (ts.map (fun t => t.root.2)) j := by
      unfold sumList
      simp only [cs,List.map_map,Function.comp_def]
      congr 1
      apply List.map_congr_left
      intro c hc
      exact capState_val ((cap.2 c hc).root)
    have value : (p.val : Int) - r.transition.update j - ((cs.map Fin.val).sum : Int) = (z j : Int) := by
      have e := valid.2.2.1 j
      rw [slotSum]
      change (↑(capState B (x j)).val : Int) - _ - _ = _
      rw [capState_val cap.1]
      omega
    refine ⟨.node red.transition (dropCoordinate j z) (dropCoordinate j x) us,?_ ,rfl⟩
    have redLabel : red.label.holds (dropCoordinate j z) := by
      change (r.label.coordinateSlice j _).holds (dropCoordinate j z)
      rw [value,PathFormula.coordinateSlice_correct,Int.toNat_natCast,insert_drop]
      exact ⟨Int.natCast_nonneg _,label⟩
    apply Tree.valid_node (labelledRule_witness.mpr ⟨red,hr',rfl,redLabel⟩) _ _ good
    · change us.map (fun t => t.root.1) = r.transition.children.zip cs
      rw [states,← valid.2.1]
      exact (zip_map_pair ..).symm
    · intro i
      change (x (skipCoordinate j i) : Int) = r.transition.update (skipCoordinate j i) +
        (z (skipCoordinate j i) : Int) + (sumList (us.map (fun t => t.root.2)) i : Int)
      rw [outputs,sumList_dropCoordinate]
      exact valid.2.2.1 (skipCoordinate j i)
termination_by sizeOf t
decreasing_by
  subst t
  exact Tree.child_size_lt hc
where
  collect (ts : List (Tree (d+1) Q))
      (h : ∀ c ∈ ts, ∃ u : Tree d (Q × Fin (B+1)),
        u.Valid (labelledSystem (projectRules j B rs)) ∧
          u.root = ((c.root.1,capState B (c.root.2 j)),dropCoordinate j c.root.2)) :
      ∃ us : List (Tree d (Q × Fin (B+1))),
        us.map (fun t => t.root.1) = ts.map (fun t => (t.root.1,capState B (t.root.2 j))) ∧
        us.map (fun t => t.root.2) = (ts.map (fun t => t.root.2)).map (dropCoordinate j) ∧
        ∀ u ∈ us, u.Valid (labelledSystem (projectRules j B rs)) := by
    induction ts with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons c cs ih =>
      obtain ⟨u,hu,root⟩ := h c (by simp)
      obtain ⟨us,states,values,all⟩ := ih (fun a ha => h a (by simp [ha]))
      have q := congrArg Prod.fst root
      have x := congrArg Prod.snd root
      refine ⟨u::us,by simp [q,states],by simp [x,values],?_⟩
      intro t ht
      exact (List.mem_cons.mp ht).elim (fun eq => eq.symm ▸ hu) (all t)

theorem Tree.lift_capped {rs : List (LabelledRule Q (d+1))} (j : Fin (d+1)) (B : Nat)
    (u : Tree d (Q × Fin (B+1))) (valid : u.Valid (labelledSystem (projectRules j B rs))) :
    ∃ t : Tree (d+1) Q, t.Valid (labelledSystem rs) ∧ t.Capped j B ∧
      t.root = (u.root.1.1,insertCoordinate j u.root.1.2.val u.root.2) := by
  cases u with
  | node τ z x us =>
    rw [Tree.Valid] at valid
    obtain ⟨red,hRed,eq,label⟩ := labelledRule_witness.mp valid.1
    subst τ
    obtain ⟨r,hr,rem⟩ := List.mem_flatMap.mp hRed
    obtain ⟨p,_,rem⟩ := List.mem_flatMap.mp rem
    obtain ⟨cs,mem,rfl⟩ := List.mem_map.mp rem
    have len := ((wordsOfLength_correct ..).mp mem).1
    let value := (p.val : Int) - r.transition.update j - ((cs.map Fin.val).sum : Int)
    have redLabel : (r.label.coordinateSlice j value).holds z := label
    obtain ⟨nonnegative,oldLabel⟩ := (PathFormula.coordinateSlice_correct ..).mp redLabel
    have children : ∀ v ∈ us, ∃ t : Tree (d+1) Q,
        t.Valid (labelledSystem rs) ∧ t.Capped j B ∧
          t.root = (v.root.1.1,insertCoordinate j v.root.1.2.val v.root.2) :=
      fun v hv => lift_capped j B v (valid.2.2.2 v hv)
    obtain ⟨ts,states,outputs,each⟩ := collect us children
    have zip : us.map (fun t => t.root.1) = r.transition.children.zip cs := valid.2.1
    have unzipped := congrArg (List.map Prod.fst) zip
    have removed := congrArg (List.map Prod.snd) zip
    rw [List.map_fst_zip (Nat.le_of_eq len.symm)] at unzipped
    rw [List.map_snd_zip (Nat.le_of_eq len)] at removed
    simp only [List.map_map,Function.comp_def] at unzipped removed
    let t := Tree.node r.transition (insertCoordinate j value.toNat z) (insertCoordinate j p.val x) ts
    refine ⟨t,?_,?_,rfl⟩
    · refine Tree.valid_node (labelledRule_witness.mpr ⟨r,hr,rfl,oldLabel⟩)
        (states.trans unzipped) ?_ (fun a ha => (each a ha).1)
      intro k
      by_cases eq : k = j
      · subst k
        have slotSum : sumList (ts.map (fun t => t.root.2)) j = (cs.map Fin.val).sum := by
          rw [outputs]
          unfold sumList
          simp only [List.map_map,Function.comp_def,insertCoordinate_at]
          rw [← removed,List.map_map]
          rfl
        simp only [insertCoordinate_at,slotSum,Int.toNat_of_nonneg nonnegative]
        simp only [value]
        omega
      · let i := unskipCoordinate j k eq
        have h := valid.2.2.1 i
        have eraseSum : sumList (ts.map (fun t => t.root.2)) (skipCoordinate j i) =
            sumList (us.map (fun t => t.root.2)) i := by
          rw [outputs]
          simp [sumList,List.map_map,Function.comp_def]
        rw [← skip_unskip j k eq]
        rw [insertCoordinate_other,insertCoordinate_other,eraseSum]
        exact h
    · change (Tree.node r.transition (insertCoordinate j value.toNat z)
        (insertCoordinate j p.val x) ts).Capped j B
      rw [Tree.Capped,insertCoordinate_at]
      exact ⟨Nat.le_of_lt_succ p.isLt,fun a ha => (each a ha).2⟩
termination_by sizeOf u
decreasing_by
  subst u
  have h := List.sizeOf_lt_of_mem hv
  simp only [Tree.node.sizeOf_spec]
  omega
where
  collect (us : List (Tree d (Q × Fin (B+1))))
      (h : ∀ v ∈ us, ∃ t : Tree (d+1) Q,
        t.Valid (labelledSystem rs) ∧ t.Capped j B ∧
          t.root = (v.root.1.1,insertCoordinate j v.root.1.2.val v.root.2)) :
      ∃ ts : List (Tree (d+1) Q),
        ts.map (fun t => t.root.1) = us.map (fun v => v.root.1.1) ∧
        ts.map (fun t => t.root.2) = us.map (fun v => insertCoordinate j v.root.1.2.val v.root.2) ∧
        ∀ t ∈ ts, t.Valid (labelledSystem rs) ∧ t.Capped j B := by
    induction us with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons u us ih =>
      obtain ⟨t,ht,cap,root⟩ := h u (by simp)
      obtain ⟨ts,states,values,all⟩ := ih (fun v hv => h v (by simp [hv]))
      have q := congrArg Prod.fst root
      have x := congrArg Prod.snd root
      refine ⟨t::ts,by simp [q,states],by simp [x,values],?_⟩
      intro v hv
      exact (List.mem_cons.mp hv).elim (fun eq => eq.symm ▸ ⟨ht,cap⟩) (all v)

theorem capped_root_projection {rs : List (LabelledRule Q (d+1))}
    (j : Fin (d+1)) (B : Nat) (p : Q) (x : Vec (d+1)) :
    (∃ t : Tree (d+1) Q, t.Valid (labelledSystem rs) ∧ t.Capped j B ∧ t.root = (p,x)) ↔
      x j ≤ B ∧ Reach (labelledSystem (projectRules j B rs)) (p,capState B (x j)) (dropCoordinate j x) := by
  constructor
  · rintro ⟨t,valid,cap,eq⟩
    have bound := cap.root
    rw [eq] at bound
    obtain ⟨u,validU,eqU⟩ := t.project_capped j B valid cap
    rw [eq] at eqU
    exact ⟨bound,u,eqU,validU⟩
  · rintro ⟨bounded,u,root,valid⟩
    obtain ⟨t,validT,cap,eq⟩ := u.lift_capped j B valid
    rw [root] at eq
    simp only [capState_val bounded,insert_drop] at eq
    exact ⟨t,validT,cap,eq⟩

end AckermannBVASS
