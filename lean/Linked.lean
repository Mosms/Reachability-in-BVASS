import TwoRank
namespace AckermannBVASS.Joint.PlaneRank
variable {V : OrdinaryVASS d} {i j : Fin d} {p q : Fin V.states}

theorem short_live (live : Effective.active V) (j : Fin d) :
    ∃ p w, EffectWalk V.edge p p w ∧ w.length ≤ V.states ∧ wordEffect w j ≠ 0 := by
  obtain ⟨p,w,t,ne⟩ := live j
  obtain ⟨ps,eq,each⟩ := short_cycles_generate t
  apply Classical.byContradiction
  intro no
  apply ne
  rw [← eq]
  clear ne eq
  induction ps with
  | nil => simp [wordEffect]
  | cons a ps ih =>
    obtain ⟨len,u,h⟩ := each _ List.mem_cons_self
    have zero : wordEffect a j = 0 := Classical.byContradiction (fun nz => no ⟨u,a,h,len,nz⟩)
    rw [List.flatten_cons,wordEffect_append]
    simp [addEffect,zero,ih (fun z m => each _ (List.mem_cons_of_mem _ m))]

theorem fare_le (walk : EffectWalk V.edge p q w) (le : w.length ≤ V.states) (i : Fin d) :
    (wordEffect w i).natAbs ≤ fare V :=
  Nat.le_trans (wordEffect_abs_le ..) (Siblings.summand (List.mem_map.mpr
    ⟨w,(boundedWords_correct ..).mpr ⟨le,V.walk_symbols walk⟩,rfl⟩))

theorem slope (h : Linked V i j) (live : Effective.active V) (walk : EffectWalk V.edge p p w) :
    (wordEffect w i).natAbs ≤ fare V * (wordEffect w j).natAbs := by
  obtain ⟨q,v,t,le,nz⟩ := short_live live j
  obtain ⟨a,b,ne,g⟩ := h
  have eq : wordEffect v j * wordEffect w i = wordEffect v i * wordEffect w j := by
    have e : a*(wordEffect v j * wordEffect w i - wordEffect v i * wordEffect w j) = 0 := by
      rw [Int.mul_sub,Int.mul_left_comm a (wordEffect v j),g _ _ walk,← Int.mul_assoc a,
          g _ _ t,Int.mul_left_comm (wordEffect v j) b,Int.mul_assoc,Int.sub_self]
    have := (Int.mul_eq_zero.mp e).resolve_left ne
    omega
  have pos : 0 < (wordEffect v j).natAbs := by omega
  apply Nat.le_trans (Nat.le_mul_of_pos_left _ pos)
  rw [← Int.natAbs_mul,eq,Int.natAbs_mul]
  exact Nat.mul_le_mul_right _ (fare_le t le _)

def band (F B : Nat) := F + F*(B+F)

theorem swing (conn : Strong V) (h : Linked V i j) (live : Effective.active V)
    (walk : EffectWalk V.edge p q w) (lo : (wordEffect w j).natAbs ≤ B) :
    (wordEffect w i).natAbs ≤ band (fare V) B := by
  let ret := route V q p conn
  have hi := slope h live (walk.append ret.property.2)
  have m := fare_le ret.property.2 ret.property.1 i
  have n := fare_le ret.property.2 ret.property.1 j
  rw [wordEffect_append] at hi
  simp only [addEffect] at hi
  have gap := Nat.mul_le_mul_left (fare V)
    (Nat.le_trans (Int.natAbs_add_le (wordEffect w j) (wordEffect ret.val j)) (Nat.add_le_add lo n))
  unfold band
  omega

theorem linked_strip (conn : Strong V) (h : Linked V i j) (live : Effective.active V)
    (run : Path V.graph p x q y) (a : x j ≤ B) (b : y j ≤ B) :
    x i ≤ y i + band (fare V) B ∧ y i ≤ x i + band (fare V) B := by
  obtain ⟨w,t,r⟩ := V.path_executes_iff.mp run
  have hi := congrFun r.output i
  have hj := congrFun r.output j
  simp only [intVec,addEffect] at hi hj
  have := swing conn h live t (B := B) (by omega)
  omega

theorem fixed_pair (h : Determines V i j) (run : Path V.graph p x p y)
    (a : x i = y i) (b : x j = y j) : x = y := by
  obtain ⟨w,t,r⟩ := V.path_executes_iff.mp run
  have hi := congrFun r.output i
  have hj := congrFun r.output j
  simp only [intVec,addEffect] at hi hj
  have e := h _ _ t (by omega) (by omega)
  funext k
  have := congrFun r.output k
  simp [intVec,addEffect,e] at this
  omega
end AckermannBVASS.Joint.PlaneRank
