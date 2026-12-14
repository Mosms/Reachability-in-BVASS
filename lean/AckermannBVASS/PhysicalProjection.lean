import AckermannBVASS.CoordinateDeletion
import AckermannBVASS.FailureDomain

namespace AckermannBVASS

variable {n m : Nat}

def packState (p : Fin n × Fin (m+1)) : Fin (n*(m+1)) :=
  ⟨p.1.val*(m+1)+p.2.val,by
    have eq : p.1.val*(m+1)+(m+1) = (p.1.val+1)*(m+1) := by
      simp [Nat.add_mul]
    have first : p.1.val*(m+1)+p.2.val < p.1.val*(m+1)+(m+1) :=
      Nat.add_lt_add_left p.2.isLt _
    rw [eq] at first
    exact Nat.lt_of_lt_of_le first (Nat.mul_le_mul_right _ p.1.isLt)⟩

def unpackState (p : Fin (n*(m+1))) : Fin n × Fin (m+1) :=
  (⟨p.val/(m+1),(Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mpr p.isLt⟩,
    ⟨p.val%(m+1),Nat.mod_lt _ (Nat.zero_lt_succ _)⟩)

theorem pack_unpackState (p : Fin (n*(m+1))) : packState (unpackState p) = p := by
  apply Fin.ext
  change p.val/(m+1)*(m+1)+p.val%(m+1) = p.val
  rw [Nat.mul_comm (p.val/(m+1))]
  exact Nat.div_add_mod _ _

theorem unpack_packState (p : Fin n × Fin (m+1)) : unpackState (packState p) = p := by
  obtain ⟨u,v⟩ := p
  have pos : 0 < m+1 := Nat.zero_lt_succ _
  apply Prod.ext <;> apply Fin.ext
  · change (u.val*(m+1)+v.val)/(m+1) = u.val
    rw [Nat.add_comm, Nat.mul_comm u.val, Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt v.isLt, Nat.zero_add]
  · change (u.val*(m+1)+v.val)%(m+1) = v.val
    rw [Nat.add_comm]
    simp [Nat.mod_eq_of_lt v.isLt]

theorem packState_injective {a b : Fin n × Fin (m+1)} (h : packState a = packState b) : a = b := by
  have h' := congrArg unpackState h
  rwa [unpack_packState,unpack_packState] at h'

abbrev OrdinaryVASS.projectBounded (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (B : Nat) :
    OrdinaryVASS d :=
  ⟨V.states*(B+1), V.edges.flatMap fun e =>
    (List.finRange (B+1)).flatMap fun a =>
      ((List.finRange (B+1)).filter fun b => decide ((b.val : Int) = (a.val : Int)+e.update j)).map
        (fun b => ⟨packState (e.source,a),packState (e.target,b),dropCoordinate j e.update⟩)⟩

theorem OrdinaryVASS.projectBounded_edge (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (B : Nat)
    (p q : Fin V.states × Fin (B+1)) (v : Effect d) :
    (V.projectBounded j B).edge (packState p) (packState q) v ↔ dropEdges j B V.edge p q v := by
  change (⟨packState p,packState q,v⟩ : Edge _ d) ∈ (V.projectBounded j B).edges ↔ _
  simp only [OrdinaryVASS.projectBounded,List.mem_flatMap,List.mem_map,List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨e,he,u,_,r,⟨_,eq⟩,same⟩
    have eqP : (e.source,u) = p := packState_injective (congrArg Edge.source same)
    have eqQ : (e.target,r) = q := packState_injective (congrArg Edge.target same)
    have eqE : dropCoordinate j e.update = v := congrArg Edge.update same
    refine ⟨e.update,?_,?_,eqE.symm⟩
    · have ep := congrArg Prod.fst eqP
      have eq := congrArg Prod.fst eqQ
      change (⟨p.1,q.1,e.update⟩ : Edge _ _) ∈ V.edges
      rw [← ep,← eq]
      cases e
      exact he
    · rw [← eqP,← eqQ]
      exact eq
  · rintro ⟨e,he,eq,rfl⟩
    exact ⟨⟨p.1,q.1,e⟩,he,p.2,List.mem_finRange _,q.2,⟨List.mem_finRange _,eq⟩,
      by cases p; cases q; rfl⟩

theorem OrdinaryVASS.projectBounded_walk (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (B : Nat)
    (p q : Fin V.states × Fin (B+1)) (w : List (Effect d)) :
    EffectWalk (V.projectBounded j B).edge (packState p) (packState q) w ↔
      EffectWalk (dropEdges j B V.edge) p q w := by
  constructor
  · intro h
    have all {a b : Fin (V.states*(B+1))} {w : List (Effect d)}
        (walk : EffectWalk (V.projectBounded j B).edge a b w) :
        EffectWalk (dropEdges j B V.edge) (unpackState a) (unpackState b) w := by
      induction walk with
      | nil => exact .nil
      | @cons a u e b w edge _ ih =>
        have step := (V.projectBounded_edge j B (unpackState a) (unpackState u) e).mp
          (by rwa [pack_unpackState,pack_unpackState])
        exact .cons step ih
    simpa only [unpack_packState] using all h
  · intro h
    induction h with
    | nil => exact .nil
    | cons edge _ ih => exact .cons ((V.projectBounded_edge j B _ _ _).mpr edge) ih

theorem OrdinaryVASS.projectBounded_path (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (B : Nat)
    (p q : Fin V.states × Fin (B+1)) (x y : Vec d) :
    Path (V.projectBounded j B).graph (packState p) x (packState q) y ↔
      Executes (dropEdges j B V.edge) p q x y := by
  rw [OrdinaryVASS.path_executes_iff]
  unfold Executes
  simp only [V.projectBounded_walk]

private theorem boundedCounter_ends {w : List (Effect d)} {j : Fin d} {B : Nat} {x y : Vec d}
    (run : Trace (intVec x) w (intVec y)) (bound : boundedCounter j B x w) :
    x j ≤ B ∧ y j ≤ B := by
  have first := bound [] w rfl
  have last := bound w [] (List.append_nil w).symm
  have eq := congrFun run.output j
  simp only [intVec,addEffect] at eq
  constructor
  · simpa [wordEffect] using first
  · omega

/-- The exact finite ordinary-VASS reduction on the forward cover failure domain. -/
theorem OrdinaryVASS.failure_reduce (V : OrdinaryVASS (d+1)) (b x y : Vec (d+1))
    (p q : Fin V.states) (failure : ¬ CoverAt V.graph b p x) :
    Path V.graph p x q y ↔
    ∃ (j : Fin (d+1)) (a₁ : x j ≤ V.failureBound b) (a₂ : y j ≤ V.failureBound b),
      Path (V.projectBounded j (V.failureBound b)).graph
        (packState (p,⟨x j,by omega⟩)) (dropCoordinate j x)
        (packState (q,⟨y j,by omega⟩)) (dropCoordinate j y) := by
  constructor
  · intro h
    obtain ⟨w,walk,run⟩ := (V.path_executes_iff).mp h
    obtain ⟨j,hj⟩ := V.failure_walk_bounded walk run failure
    have endpoints := boundedCounter_ends run hj
    refine ⟨j,endpoints.1,endpoints.2,?_⟩
    exact (V.projectBounded_path j (V.failureBound b) _ _ _ _).mpr
      (delete_coordinate j (V.failureBound b) walk run hj endpoints.1 endpoints.2)
  · rintro ⟨j,a₁,a₂,projected⟩
    have small := (V.projectBounded_path j (V.failureBound b) _ _ _ _).mp projected
    obtain ⟨w,walk,run,_⟩ := restore_coordinate j (V.failureBound b) small
    exact (V.path_executes_iff).mpr ⟨w,walk,by simpa only [insert_drop] using run⟩

def Edge.reversed (e : Edge (Fin n) d) : Edge (Fin n) d :=
  ⟨e.target,e.source,negEffect e.update⟩

theorem Edge.reversed_reversed (e : Edge (Fin n) d) : e.reversed.reversed = e := by
  cases e
  simp only [Edge.reversed,Edge.mk.injEq,true_and]
  funext j
  simp [negEffect]

abbrev OrdinaryVASS.reversed (V : OrdinaryVASS d) : OrdinaryVASS d :=
  ⟨V.states,V.edges.map Edge.reversed⟩

theorem OrdinaryVASS.reversed_edge (V : OrdinaryVASS d) (p q : Fin V.states) (e : Effect d) :
    V.reversed.edge p q e ↔ reverseEdges V.edge p q e := by
  change (⟨p,q,e⟩ : Edge _ _) ∈ V.edges.map Edge.reversed ↔
    (⟨q,p,negEffect e⟩ : Edge _ _) ∈ V.edges
  constructor
  · rintro h
    obtain ⟨a,ha,eq⟩ := List.mem_map.mp h
    have rev := congrArg Edge.reversed eq
    rw [Edge.reversed_reversed] at rev
    change a = (⟨q,p,negEffect e⟩ : Edge _ _) at rev
    exact rev ▸ ha
  · intro h
    apply List.mem_map.mpr
    refine ⟨(⟨q,p,negEffect e⟩ : Edge _ _),h,?_⟩
    exact (Edge.reversed_reversed (⟨p,q,e⟩ : Edge _ _))

theorem OrdinaryVASS.reversed_path (V : OrdinaryVASS d) (p q : Fin V.states) (x y : Vec d) :
    Path V.reversed.graph q y p x ↔ Path V.graph p x q y := by
  have edges : V.reversed.edge = reverseEdges V.edge := by
    funext p q e
    exact propext (V.reversed_edge p q e)
  rw [OrdinaryVASS.path_executes_iff,OrdinaryVASS.path_executes_iff,edges]
  exact ⟨Executes.unreverse_run,Executes.reverse_run⟩

theorem OrdinaryVASS.reverse_failure_reduce (V : OrdinaryVASS (d+1)) (b x y : Vec (d+1))
    (p q : Fin V.states) (failure : ¬ CoverAt V.reversed.graph b q y) :
    Path V.graph p x q y ↔
    ∃ (j : Fin (d+1)) (a₁ : y j ≤ V.reversed.failureBound b) (a₂ : x j ≤ V.reversed.failureBound b),
      Path (V.reversed.projectBounded j (V.reversed.failureBound b)).graph
        (packState (q,⟨y j,by omega⟩)) (dropCoordinate j y)
        (packState (p,⟨x j,by omega⟩)) (dropCoordinate j x) :=
  (V.reversed_path p q x y).symm.trans (V.reversed.failure_reduce b y x q p failure)

end AckermannBVASS
