import AckermannBVASS.PathGrades

namespace AckermannBVASS

abbrev OrdinaryVASS.gradeTagged (V : OrdinaryVASS d) (row : Effect d) (S : Nat) : OrdinaryVASS d :=
  ⟨V.states*(2*S+1), V.edges.flatMap fun e =>
    (List.finRange (2*S+1)).flatMap fun a =>
      ((List.finRange (2*S+1)).filter (fun b => decide
        (tagGrade S b = tagGrade S a + grade row e.update))).map
        (fun b => ⟨packState (e.source,a),packState (e.target,b),e.update⟩)⟩

theorem OrdinaryVASS.gradeTagged_edge (V : OrdinaryVASS d) (row : Effect d) (S : Nat)
    (p q : Fin V.states × Fin (2*S+1)) (e : Effect d) :
    (V.gradeTagged row S).edge (packState p) (packState q) e ↔ gradeEdges row S V.edge p q e := by
  change (⟨packState p,packState q,e⟩ : Edge _ d) ∈ (V.gradeTagged row S).edges ↔ _
  simp only [OrdinaryVASS.gradeTagged,List.mem_flatMap,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨a,ha,u,_,r,⟨_,eq⟩,same⟩
    have eqP : (a.source,u) = p := packState_injective (congrArg Edge.source same)
    have eqQ : (a.target,r) = q := packState_injective (congrArg Edge.target same)
    have eqE : a.update = e := congrArg Edge.update same
    refine ⟨?_,?_⟩
    · have ep := congrArg Prod.fst eqP
      have eq := congrArg Prod.fst eqQ
      change (⟨p.1,q.1,e⟩ : Edge _ _) ∈ V.edges
      rw [← ep,← eq,← eqE]
      cases a
      exact ha
    · change tagGrade S q.2 = tagGrade S p.2+grade row e
      rw [← eqP,← eqQ,← eqE]
      exact eq
  · rintro ⟨he,eq⟩
    exact ⟨⟨p.1,q.1,e⟩,he,p.2,List.mem_finRange _,q.2,⟨List.mem_finRange _,eq⟩,
      by cases p; cases q; rfl⟩

theorem OrdinaryVASS.gradeTagged_walk (V : OrdinaryVASS d) (row : Effect d) (S : Nat)
    (p q : Fin V.states × Fin (2*S+1)) (w : List (Effect d)) :
    EffectWalk (V.gradeTagged row S).edge (packState p) (packState q) w ↔
      EffectWalk (gradeEdges row S V.edge) p q w := by
  constructor
  · intro h
    have all {a b : Fin (V.states*(2*S+1))} {w : List (Effect d)}
        (walk : EffectWalk (V.gradeTagged row S).edge a b w) :
        EffectWalk (gradeEdges row S V.edge) (unpackState a) (unpackState b) w := by
      induction walk with
      | nil => exact .nil
      | @cons p q a r w edge _ ih =>
        have step := (V.gradeTagged_edge row S (unpackState p) (unpackState q) a).mp
          (by rwa [pack_unpackState,pack_unpackState])
        exact .cons step ih
    simpa only [unpack_packState] using all h
  · intro h
    induction h with
    | nil => exact .nil
    | cons edge _ ih => exact .cons ((V.gradeTagged_edge row S _ _ _).mpr edge) ih

theorem OrdinaryVASS.gradeTagged_path (V : OrdinaryVASS d) (row : Effect d) (S : Nat)
    (p q : Fin V.states × Fin (2*S+1)) (x y : Vec d) :
    Path (V.gradeTagged row S).graph (packState p) x (packState q) y ↔
      Executes (gradeEdges row S V.edge) p q x y := by
  rw [OrdinaryVASS.path_executes_iff]
  unfold Executes
  simp only [V.gradeTagged_walk]

theorem OrdinaryVASS.gradeTagged_closed (V : OrdinaryVASS d) (row : Effect d) (S : Nat)
    (p : Fin (V.states*(2*S+1))) {w : List (Effect d)}
    (cycle : EffectWalk (V.gradeTagged row S).edge p p w) :
    EffectWalk V.edge (unpackState p).1 (unpackState p).1 w ∧ grade row (wordEffect w) = 0 := by
  have tagged := (V.gradeTagged_walk row S (unpackState p) (unpackState p) w).mp
    (by rwa [pack_unpackState])
  exact ⟨(gradeWalk_forget tagged).1,grade_closed_zero tagged⟩

theorem wordEffect_of_trace {w : List (Effect d)} {x y : Vec d} (run : Trace (intVec x) w (intVec y)) :
    wordEffect w = fun j => (y j : Int)-(x j : Int) := by
  funext j
  have eq := congrFun run.output j
  simp only [intVec,addEffect] at eq
  omega

theorem OrdinaryVASS.grade_slice_reduce (V : OrdinaryVASS d) (h : Effect d) (S : Nat)
    (p q : Fin V.states) (x y : Vec d) (theta : Int)
    (slice : grade h (fun j => (y j : Int)-(x j : Int)) = theta)
    (closed : ∀ a w, EffectWalk V.edge a a w → 0 ≤ grade h (wordEffect w))
    (returnLow returnHigh : Fin V.states → List (Effect d))
    (lowPath : ∀ r, EffectWalk V.edge r p (returnLow r))
    (highPath : ∀ r, EffectWalk V.edge q r (returnHigh r))
    (lo : ∀ r, grade h (wordEffect (returnLow r)) ≤ (S : Int))
    (hi : ∀ r, theta+grade h (wordEffect (returnHigh r)) ≤ (S : Int))
    (a b : Fin (2*S+1)) (init : tagGrade S a = 0) (endGrade : tagGrade S b = theta) :
    Path V.graph p x q y ↔
      Path (V.gradeTagged h S).graph (packState (p,a)) x (packState (q,b)) y := by
  rw [V.gradeTagged_path, V.path_executes_iff]
  constructor
  · rintro ⟨w,walk,trace⟩
    have final : grade h (wordEffect w) = theta := (congrArg (grade h) (wordEffect_of_trace trace)).trans slice
    have good := grade_bounded_by_returns walk h theta final closed returnLow returnHigh lowPath highPath S lo hi
    have tagged : EffectWalk (gradeEdges h S V.edge) (p,a) (q,b) w := by
      apply lift_grade_walk walk h S
      · rwa [init]
      · simp [init,endGrade,final]
    exact ⟨w,tagged,trace⟩
  · rintro ⟨w,walk,trace⟩
    exact ⟨w,(gradeWalk_forget walk).1,trace⟩

end AckermannBVASS
