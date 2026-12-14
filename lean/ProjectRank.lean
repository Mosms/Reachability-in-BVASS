import OrdinaryRank
namespace AckermannBVASS.Joint
open Dimension Eliminate

theorem reversed_rank {V : OrdinaryVASS d} (ok : Rank V r) : Rank V.reversed r := by
  obtain ⟨L,len,g⟩ := ok
  refine ⟨L,len,?_⟩
  intro p w path
  have eq : V.reversed.edge = reverseEdges V.edge :=
    funext fun i => funext fun j => funext fun a => propext (V.reversed_edge i j a)
  rw [eq] at path
  obtain ⟨k,ne,s⟩ := g _ _ path.unreverse_walk
  rw [wordEffect_reverseWord] at s
  refine ⟨-k,by omega,?_⟩
  rw [show scale (-k) (wordEffect w) = scale k (negEffect (wordEffect w)) by
    funext i; simp [scale,negEffect,Int.neg_mul,Int.mul_neg]]
  exact s

variable {V : OrdinaryVASS (d+1)} (j : Fin (d+1)) (B : Nat)

theorem restoreWalk {p q : Fin (V.projectBounded j B).states}
    (path : EffectWalk (V.projectBounded j B).edge p q w) :
    ∃ u, EffectWalk V.edge (unpackState p).1 (unpackState q).1 u ∧
      ((unpackState q).2.val : Int) = (unpackState p).2.val + wordEffect u j ∧
      wordEffect w = dropCoordinate j (wordEffect u) := by
  induction path with
  | nil => exact ⟨_,.nil,by simp [wordEffect],by funext i; simp [wordEffect,dropCoordinate]⟩
  | @cons p q a r w e t ih =>
    have drop : dropEdges j B V.edge (unpackState p) (unpackState q) a := by
      rw [← V.projectBounded_edge,pack_unpackState,pack_unpackState]
      exact e
    obtain ⟨v,hv,eq,rfl⟩ := drop
    obtain ⟨u,g,b,h⟩ := ih
    refine ⟨v::u,.cons hv g,?_,?_⟩
    · rw [b,eq,wordEffect_cons]; simp [addEffect,Int.add_assoc]
    · rw [wordEffect_cons,wordEffect_cons,h]; rfl

theorem eraseSpan {L : List (Effect (d+1))} (s : Span L x) :
    Span (L.map (dropCoordinate j)) (dropCoordinate j x) := by
  induction s with
  | zero => exact .zero
  | unit m => exact .unit (List.mem_map.mpr ⟨_,m,rfl⟩)
  | add _ _ l r => exact .add l r
  | mul k _ ih => exact .mul k ih

def Visible (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) :=
  ∃ p u, EffectWalk V.edge p p u ∧ wordEffect u j ≠ 0

theorem projected_rank (ok : Rank V r) : Rank (V.projectBounded j B) r := by
  obtain ⟨L,len,g⟩ := ok
  refine ⟨L.map (dropCoordinate j),by simpa,?_⟩
  intro p w path
  obtain ⟨u,t,_,eq⟩ := restoreWalk j B (V := V) path
  obtain ⟨k,ne,h⟩ := g _ _ t
  rw [eq]
  exact ⟨k,ne,eraseSpan j h⟩

theorem projected_drop (ok : Rank V r) (vis : Visible V j) :
    0 < r ∧ Rank (V.projectBounded j B) (r-1) := by
  let h := unitCoeff j 1
  obtain ⟨L,len,span⟩ := ok
  have ex : ∃ g ∈ L, dot h g ≠ 0 := by
    apply Classical.byContradiction
    intro no
    obtain ⟨p,u,t,nz⟩ := vis
    obtain ⟨k,ne,s⟩ := span _ _ t
    have z := annihilate (h := h) (fun g hg =>
      Classical.byContradiction fun ng => no ⟨g,hg,ng⟩) s
    rw [dot_unit,Int.one_mul] at z
    exact Int.mul_ne_zero ne nz z
  obtain ⟨g,mem,nz⟩ := ex
  obtain ⟨A,C,rfl⟩ := List.append_of_mem mem
  simp only [List.length_append,List.length_cons] at len
  refine ⟨by omega,((A++C).map (cancel h g)).map (dropCoordinate j),
    by simp only [List.length_map,List.length_append]; omega,?_⟩
  intro p w path
  obtain ⟨u,t,f,eq⟩ := restoreWalk j B (V := V) path
  obtain ⟨k,ne,gen⟩ := span _ _ t
  have z : wordEffect u j = 0 := by omega
  have e : cancel h g (scale k (wordEffect u)) = scale (dot h g * k) (wordEffect u) := by
    have zero : dot h (scale k (wordEffect u)) = 0 := by rw [dot_unit]; simp [scale,z]
    funext i
    simp only [cancel,zero,scale,Int.zero_mul,Int.sub_zero,Int.mul_assoc]
  rw [eq]
  exact ⟨_,Int.mul_ne_zero nz ne,eraseSpan j (e ▸ reduce_span (h := h) gen)⟩

def inert (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) :=
  V.shortCycles.all fun c => wordEffect c.2 j == 0

theorem inert_spec : inert V j = true ↔ ¬ Visible V j := by
  constructor
  · rintro h ⟨p,u,t,ne⟩
    apply ne
    obtain ⟨pieces,eq,each⟩ := short_cycles_generate t
    rw [← eq]
    clear ne t eq
    induction pieces with
    | nil => simp [wordEffect]
    | cons a l ih =>
      obtain ⟨size,v,hv⟩ := each a List.mem_cons_self
      have e : wordEffect a j = 0 := beq_iff_eq.mp (List.all_eq_true.mp h (v,a)
        ((V.shortCycles_correct ..).mpr ⟨size,hv⟩))
      rw [List.flatten_cons,wordEffect_append]
      exact (congrArg (· + wordEffect l.flatten j) e).trans
        (by simp [ih (fun z hz => each z (List.mem_cons_of_mem _ hz))])
  · intro h
    apply List.all_eq_true.mpr
    intro c hc
    apply beq_iff_eq.mpr
    exact Classical.byContradiction fun nz => h ⟨_,_,((V.shortCycles_correct ..).mp hc).2,nz⟩

def nextRank (V : OrdinaryVASS (d+1)) (j : Fin (d+1)) (r : Nat) :=
  if inert V j then r else r-1

theorem next_ok (ok : Rank V r) : Rank (V.projectBounded j B) (nextRank V j r) := by
  unfold nextRank
  split
  · exact projected_rank j B ok
  · rename_i h
    exact (projected_drop j B ok (Classical.byContradiction (fun no => h ((inert_spec ..).mpr no)))).2
end AckermannBVASS.Joint
