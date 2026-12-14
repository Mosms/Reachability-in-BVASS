import AckermannBVASS.PathSkeleton
import AckermannBVASS.PathGrades
import AckermannBVASS.OrdinaryCycles

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

theorem GapPath.grade_le {E : Q → Q → Effect d → Prop}
    {p q : Q} {w u : List (Effect d)} {ports : List Q} {gaps : List (List (Effect d))}
    (dec : GapPath E p q w u ports gaps) (h : Effect d)
    (nonneg : ∀ r loop, EffectWalk E r r loop → 0 ≤ grade h (wordEffect loop)) :
    grade h (wordEffect u) ≤ grade h (wordEffect w) := by
  induction dec with
  | @last p c cyc =>
    have lo := nonneg p c cyc
    have ne : wordEffect ([] : List (Effect d)) = (fun _ => 0) := rfl
    simpa [ne,grade_zero] using lo
  | @keep p c r a q w u ports gaps cyc edge tail ih =>
    rw [wordEffect_append,wordEffect_cons,wordEffect_cons,grade_add,grade_add,grade_add]
    have cLo := nonneg p c cyc
    omega

def OrdinaryVASS.shortWalks (V : OrdinaryVASS d) (p q : Fin V.states) : List (List (Effect d)) :=
  (boundedWords (V.edges.map Edge.update) V.states).filter (V.walk? p q)

theorem OrdinaryVASS.shortWalks_sound (V : OrdinaryVASS d) (p q : Fin V.states)
    {w : List (Effect d)} (h : w ∈ V.shortWalks p q) : EffectWalk V.edge p q w :=
  (V.walk_correct p q w).mp ((List.mem_filter.mp h).2)

theorem OrdinaryVASS.shortWalks_complete (V : OrdinaryVASS d) (p q : Fin V.states)
    {w : List (Effect d)} (h : EffectWalk V.edge p q w) (small : w.length ≤ V.states) :
    w ∈ V.shortWalks p q :=
  List.mem_filter.mpr
    ⟨(boundedWords_correct _ _ _).mpr ⟨small,V.walk_symbols h⟩,(V.walk_correct _ _ _).mpr h⟩

theorem OrdinaryVASS.shorter_no_heavier (V : OrdinaryVASS d) (h : Effect d)
    (closed : ∀ a w, EffectWalk V.edge a a w → 0 ≤ grade h (wordEffect w))
    {p q : Fin V.states} {w : List (Effect d)} (walk : EffectWalk V.edge p q w) :
    ∃ u ∈ V.shortWalks p q, grade h (wordEffect u) ≤ grade h (wordEffect w) := by
  obtain ⟨u,ports,gaps,dec,len⟩ := ordinary_finite_gap_decomposition walk
  exact ⟨u,V.shortWalks_complete p q dec.residual (Nat.le_trans (Nat.le_succ _) len),dec.grade_le h closed⟩

private theorem int_min?_le (values : List Int) {m a : Int} (minOk : values.min? = some m)
    (member : a ∈ values) : m ≤ a := by
  induction values generalizing m with
  | nil => cases member
  | cons h t ih =>
    cases t with
    | nil =>
      simp at minOk
      have b := List.mem_singleton.mp member
      omega
    | cons b t =>
      have step : (h::b::t).min? = some (min h ((b::t).min?.getD b)) := by
        simp [List.min?_cons]
      have eq : m = min h ((b::t).min?.getD b) := Option.some.inj (minOk.symm.trans step)
      rw [eq]
      rcases List.mem_cons.mp member with rfl | rest
      · exact Int.min_le_left ..
      · apply Int.le_trans (Int.min_le_right ..)
        cases hv : (b::t).min? with
        | none => simp at hv
        | some v =>
          exact ih hv rest

def OrdinaryVASS.potential (V : OrdinaryVASS d) (h : Effect d) (o p : Fin V.states) : Int :=
  ((V.shortWalks o p).map (fun w => grade h (wordEffect w))).min?.getD 0

/-- Shortest-path potential with a genuine witness, even for signed edge weights. -/
theorem OrdinaryVASS.potential_correct (V : OrdinaryVASS d) (h : Effect d) (o p : Fin V.states)
    (closed : ∀ a w, EffectWalk V.edge a a w → 0 ≤ grade h (wordEffect w))
    (reachable : ∃ w, EffectWalk V.edge o p w) :
    (∃ w, EffectWalk V.edge o p w ∧ grade h (wordEffect w) = V.potential h o p) ∧
      ∀ w, EffectWalk V.edge o p w → V.potential h o p ≤ grade h (wordEffect w) := by
  let scores := (V.shortWalks o p).map (fun w => grade h (wordEffect w))
  have poss : scores ≠ [] := by
    obtain ⟨w,hw⟩ := reachable
    obtain ⟨u,hu,_⟩ := V.shorter_no_heavier h closed hw
    have mem : grade h (wordEffect u) ∈ scores := List.mem_map.mpr ⟨u,hu,rfl⟩
    intro eq
    rw [eq] at mem
    cases mem
  cases he : scores.min? with
  | none => exact False.elim (poss (List.min?_eq_none_iff.mp he))
  | some m =>
    have seen := List.min?_mem he
    obtain ⟨w,hw,hm⟩ := List.mem_map.mp seen
    have pot : V.potential h o p = m := by
      change scores.min?.getD 0 = m
      rw [he]
      rfl
    refine ⟨⟨w,V.shortWalks_sound o p hw,hm.trans pot.symm⟩,fun v valid => ?_⟩
    obtain ⟨u,hu,le⟩ := V.shorter_no_heavier h closed valid
    rw [pot]
    exact Int.le_trans (int_min?_le scores he (List.mem_map.mpr ⟨u,hu,rfl⟩)) le

theorem OrdinaryVASS.potential_start (V : OrdinaryVASS d) (h : Effect d) (o : Fin V.states)
    (closed : ∀ a w, EffectWalk V.edge a a w → 0 ≤ grade h (wordEffect w)) :
    V.potential h o o = 0 := by
  obtain ⟨⟨w,hw,eq⟩,least⟩ := V.potential_correct h o o closed ⟨[],.nil⟩
  have lower := closed o w hw
  have upper := least [] .nil
  have z : grade h (wordEffect []) = 0 := grade_zero _
  rw [z] at upper
  omega

theorem OrdinaryVASS.potential_edge (V : OrdinaryVASS d) (h : Effect d) (o p q : Fin V.states)
    (closed : ∀ a w, EffectWalk V.edge a a w → 0 ≤ grade h (wordEffect w))
    (reachable : ∃ w, EffectWalk V.edge o p w) {a : Effect d} (edge : V.edge p q a) :
    0 ≤ grade h a + V.potential h o p - V.potential h o q := by
  obtain ⟨⟨w,hw,eq⟩,_⟩ := V.potential_correct h o p closed reachable
  have cw := hw.append (EffectWalk.cons edge .nil)
  have least := (V.potential_correct h o q closed ⟨_,cw⟩).2 _
    cw
  have one : wordEffect [a] = a := by funext j; simp [wordEffect]
  rw [wordEffect_append,grade_add,one,eq] at least
  omega

end AckermannBVASS
