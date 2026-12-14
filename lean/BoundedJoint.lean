import CompleteCalls
namespace AckermannBVASS.Joint.Effective.Geometric
def boundedReplace (P : Presburger n) (u v : List (Atom n)) (a : Atom n)
    (r : Reduction a P.holds)
    (each : ∀ c ∈ r.val, Family (solution ((P.rename c.free).and c.guard) (update u v c))) :
    Family (solution P (u ++ a::v)) := by
  obtain ⟨cs,spec⟩ := r
  let Y := fun c : Case a => fun x => P.holds x ∧ tests u x ∧ c.holds x ∧ tests v x
  apply union cs Y
  · intro c mem
    let A := each c mem
    refine (A.projectTo c.free).rewriteTo ?_
    intro x
    simp only [imageAt,update,solution,Presburger.holds,Presburger.rename_correct,cat,shift,Y,Case.holds]
    constructor
    · rintro ⟨z,⟨⟨hp,hg⟩,⟨hu,hc⟩,hv⟩,rfl⟩
      exact ⟨hp,hu,⟨z,⟨hg,hc⟩,rfl⟩,hv⟩
    · rintro ⟨hp,hu,⟨z,⟨hg,hc⟩,rfl⟩,hv⟩
      exact ⟨z,⟨⟨hp,hg⟩,⟨hu,hc⟩,hv⟩,rfl⟩
  · intro x
    rw [solution,cat]
    have e : tests (a::v) x ↔ a.test.holds x ∧ tests v x := by simp [tests]
    rw [e]
    constructor
    · rintro ⟨hp,hu,h,hv⟩
      obtain ⟨c,hc,t⟩ := (spec x hp).mp h
      exact ⟨c,hc,hp,hu,t,hv⟩
    · rintro ⟨c,hc,hp,hu,t,hv⟩
      exact ⟨hp,hu,(spec x hp).mpr ⟨c,hc,t⟩,hv⟩


abbrev Handler (d : Done) := ∀ {n} (A : List (Atom n)) (P : Presburger n),
  d A P → Family (solution P A)

def boundedChart {d : Done} (next : Handler d) (L : LinearChart n) (A : List (Atom n))
    (inc : Admits A L) (h : chartDone d A L inc) : Family (chart L A) := by
  match e : select L A inc with
  | .inl z =>
    rw [chartDone,e] at h
    obtain ⟨u,v,a,eq,r⟩ := z
    subst A
    have same : (inChart L).holds = L.holds := funext fun x => propext (inChart_spec ..)
    let z : Reduction a (inChart L).holds := ⟨r.val,by rw [same]; exact r.property⟩
    exact (boundedReplace (inChart L) u v a z (fun c m => next _ _ (h c m))).rewriteTo
      (by simp only [solution,same,chart,iff_self,forall_const])
  | .inr ps =>
    rw [chartDone,e] at h
    let z := ps.deep L A
    let N := z.val.1
    let C := z.val.2
    have cover := z.property
    let rest := LinearChart.shallow (N+2) L.1 L.2
    have solved : Family (fun x => ∃ U ∈ rest, chart U A x) := by
      apply union rest (fun U => chart U A) _ (fun _ => Iff.rfl)
      intro U mem
      have incl := (LinearChart.shallow_correct _ _ _ mem).2
      exact boundedChart next U A (fun a m x h => inc a m x (incl x h)) (h ⟨U,mem⟩)
    let F := solved
    have inc (x) : (∃ U ∈ rest, chart U A x) → chart L A x := by
      rintro ⟨U,mem,h,t⟩
      exact ⟨(LinearChart.shallow_correct _ _ _ mem).2 _ h,t⟩
    refine ⟨C ++ F.colours.map (fun c => c.mono inc),?_⟩
    rintro x ⟨h,t⟩
    rcases L.deep_or_shallow (N+2) h with e | ⟨U,mem,ok⟩
    · obtain ⟨c,m,hc⟩ := cover x ⟨e,t⟩
      exact ⟨c,List.mem_append_left _ m,hc⟩
    obtain ⟨c,m,hc⟩ := F.covers x ⟨U,mem,ok,t⟩
    exact ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨c,m,rfl⟩),hc⟩
termination_by L.2.length
decreasing_by exact (LinearChart.shallow_correct _ _ _ mem).1

def boundedNode {d : Done} (next : Handler d) (P : Presburger n) (A : List (Atom n))
    (h : nodeDone d A P) :
    Family (solution P A) := by
  let G := fun a : Atom n => (rule a).guard
  let Q := P.and (.all (A.map G))
  let S := Charts.arith Q
  have eq (x) : S.holds x ↔ P.holds x ∧ ∀ a ∈ A, (G a).holds x := by
    simp only [S,Charts.correct,Q,Presburger.holds,Presburger.all_correct,List.forall_mem_map]
  apply union S (fun L => chart L A)
  · intro L m
    exact boundedChart next L A (admitted (P := P) (A := A) m) (h ⟨L,m⟩)
  · intro x
    constructor
    · rintro ⟨h,t⟩
      obtain ⟨L,m,hx⟩ := (eq x).mpr ⟨h,fun a ha => (rule a).necessary x (t a ha)⟩
      exact ⟨L,m,hx,t⟩
    · rintro ⟨L,m,h,t⟩
      exact ⟨((eq x).mp ⟨L,m,h⟩).1,t⟩



def boundedPrep {d : Done} (next : Handler d) : (t : Nat) → Handler (prepDone d t)
  | 0,_,_,_,h => False.elim h
  | t+1,_,A,P,h => by
    change prepDone d (t+1) A P at h
    match e : scan A with
    | .inr _ =>
      rw [prepDone,e] at h
      exact next _ _ h
    | .inl z =>
      rw [prepDone,e] at h
      obtain ⟨u,v,a,eq,L,g⟩ := z
      subst A
      exact boundedReplace P u v a ⟨L,fun x _ => g x⟩ (fun c m =>
        boundedPrep next t _ _ (h c m))

def boundedAll (fuel : Nat) : (l : Nat) → Handler (allDone fuel l)
  | 0,_,_,_,h => False.elim h
  | l+1,_,A,P,h => boundedNode (boundedPrep (boundedAll fuel l) fuel) P A h

end AckermannBVASS.Joint.Effective.Geometric
