import UnaryPrune
namespace AckermannBVASS.UnaryPrune
variable (V : OrdinaryVASS d) (b : Vec d)
def bound := cutoff d V.states (W V) (norm b)

theorem bounded {p q : Fin V.states} (walk : EffectWalk V.edge p q w)
    (run : Trace (intVec x) w (intVec y)) (fail : ¬ CoverAt V.graph b p x) :
    ∃ j, boundedCounter j (bound V b) x w := by
  obtain ⟨t,rt,v⟩ := seed V p x
  obtain ⟨u,h,_,high⟩ := build V p x walk run v rt
  apply Classical.byContradiction
  intro no
  have big (j) : High j (bound V b) u := by
    apply high
    right
    apply Classical.byContradiction
    intro bad
    exact no ⟨j,fun a c e => Int.le_of_not_gt fun lt => bad ⟨a,c,e,Int.le_of_lt lt⟩⟩
  obtain ⟨z,_,hz,g,le⟩ := simultaneous_pruning (by unfold W; omega) (negative V p x) h big
  obtain ⟨_,_,a,f⟩ := extract V p x hz le
  exact fail ⟨_,_,V.path_executes_iff.mpr ⟨_,a,f⟩,fun j => Nat.le_trans (norm_covers b j) (g j)⟩

theorem short {p : Fin V.states} (hit : CoverAt V.graph b p x) :
    ∃ q y w, w.length ≤ bound V b ∧ EffectWalk V.edge p q w ∧
      Trace (intVec x) w (intVec y) ∧ dominates y b := by
  obtain ⟨q,y,t,g⟩ := hit
  obtain ⟨w,a,f⟩ := V.path_executes_iff.mp t
  obtain ⟨z,rt,v⟩ := seed V p x
  obtain ⟨u,h,eq,_⟩ := build V p x a f v rt
  obtain ⟨s,_,vs,dom,le⟩ := pruning_bound _ _ _ (W V) (by unfold W; omega)
    (negative V p x) u b h (by rw [eq]; exact g)
  obtain ⟨w',l,r,e⟩ := extract V p x vs le
  exact ⟨_,_,_,l,r,e,dom⟩

def need (b : Vec d) : List (Effect d) → Vec d
  | [] => b
  | a::w => updateDemand (need b w) a

theorem need_spec (w : List (Effect d)) (x : Vec d) :
    dominates x (need b w) ↔ ∃ y, Trace (intVec x) w (intVec y) ∧ dominates y b := by
  induction w generalizing x with
  | nil =>
    refine ⟨fun h => ⟨x,.nil (fun _ => Int.natCast_nonneg _),h⟩,?_⟩
    rintro ⟨y,h,g⟩
    have e : intVec y = intVec x := by
      funext j; simpa [addEffect,wordEffect] using congrFun h.output j
    rw [intVec_injective e] at g
    exact g
  | cons a w ih =>
    rw [need,← ordinary_predecessor]
    constructor
    · rintro ⟨z,eq,h⟩
      obtain ⟨y,t,g⟩ := (ih z).mp h
      refine ⟨y,.cons (fun _ => Int.natCast_nonneg _) ?_,g⟩
      rw [← show intVec z = addEffect (intVec x) a from funext eq]
      exact t
    · rintro ⟨y,t,g⟩
      cases t with
      | cons _ t =>
        let z := fun j => (addEffect (intVec x) a j).toNat
        have eq : intVec z = addEffect (intVec x) a :=
          funext fun j => Int.toNat_of_nonneg (t.start_nonneg j)
        rw [← eq] at t
        exact ⟨z,congrFun eq,(ih z).mpr ⟨y,t,g⟩⟩

def basis :=
  (List.finRange V.states).flatMap fun p =>
    (List.finRange V.states).flatMap fun q =>
      ((boundedWords (V.edges.map Edge.update) (bound V b)).filter (V.walk? p q)).map
        fun w => (p,need b w)

theorem correct (p : Fin V.states) (x : Vec d) :
    BasisCovers (basis V b) (p,x) ↔ CoverAt V.graph b p x := by
  constructor
  · rintro ⟨m,h,e,g⟩
    obtain ⟨u,_,a⟩ := List.mem_flatMap.mp h
    obtain ⟨q,_,a⟩ := List.mem_flatMap.mp a
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp a
    change u = p at e
    subst u
    obtain ⟨y,t,dom⟩ := (need_spec b w x).mp g
    exact ⟨q,y,V.path_executes_iff.mpr ⟨w,(V.walk_correct ..).mp (List.mem_filter.mp m).2,t⟩,dom⟩
  · intro h
    obtain ⟨q,y,w,l,t,f,g⟩ := short V b h
    exact ⟨(p,need b w),List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨q,List.mem_finRange _,List.mem_map.mpr ⟨w,List.mem_filter.mpr
        ⟨(boundedWords_correct ..).mpr ⟨l,V.walk_symbols t⟩,(V.walk_correct ..).mpr t⟩,rfl⟩⟩⟩,
      rfl,(need_spec b w x).mpr ⟨y,f,g⟩⟩

theorem reduce (V : OrdinaryVASS (d+1)) (b x y : Vec (d+1))
    (p q : Fin V.states) (failure : ¬ CoverAt V.graph b p x) :
    Path V.graph p x q y ↔
    ∃ (j : Fin (d+1)) (a₁ : x j ≤ bound V b) (a₂ : y j ≤ bound V b),
      Path (V.projectBounded j (bound V b)).graph
        (packState (p,⟨x j,by omega⟩)) (dropCoordinate j x)
        (packState (q,⟨y j,by omega⟩)) (dropCoordinate j y) := by
  constructor
  · intro h
    obtain ⟨w,walk,run⟩ := (V.path_executes_iff).mp h
    obtain ⟨j,hj⟩ := bounded V b walk run failure
    have endpoints : x j ≤ bound V b ∧ y j ≤ bound V b := by
      have first := hj [] w rfl
      have last := hj w [] (List.append_nil w).symm
      have eq := congrFun run.output j
      simp only [intVec,addEffect] at eq
      exact ⟨by simpa [wordEffect] using first,by omega⟩
    refine ⟨j,endpoints.1,endpoints.2,?_⟩
    exact (V.projectBounded_path j (bound V b) _ _ _ _).mpr
      (delete_coordinate j (bound V b) walk run hj endpoints.1 endpoints.2)
  · rintro ⟨j,a₁,a₂,projected⟩
    have small := (V.projectBounded_path j (bound V b) _ _ _ _).mp projected
    obtain ⟨w,walk,run,_⟩ := restore_coordinate j (bound V b) small
    exact (V.path_executes_iff).mpr ⟨w,walk,by simpa only [insert_drop] using run⟩

end AckermannBVASS.UnaryPrune
