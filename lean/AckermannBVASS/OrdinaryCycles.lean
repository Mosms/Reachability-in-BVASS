import AckermannBVASS.CycleDecomposition

namespace AckermannBVASS

def effectEq (a b : Effect d) : Bool :=
  (List.finRange d).all fun j => a j == b j

theorem effectEq_correct (a b : Effect d) : effectEq a b = true ↔ a = b := by
  constructor
  · intro h
    funext j
    exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_finRange _))
  · rintro rfl
    simp [effectEq]

def OrdinaryVASS.walk? (V : OrdinaryVASS d) (p q : Fin V.states) : List (Effect d) → Bool
  | [] => p == q
  | a::w => V.edges.any fun e =>
    (e.source == p) && effectEq e.update a && V.walk? e.target q w

theorem OrdinaryVASS.walk_correct (V : OrdinaryVASS d) (p q : Fin V.states) (w : List (Effect d)) :
    V.walk? p q w = true ↔ EffectWalk V.edge p q w := by
  induction w generalizing p with
  | nil =>
    constructor
    · intro h
      have eq : p = q := beq_iff_eq.mp h
      cases eq
      exact .nil
    · intro h
      cases h
      simp [OrdinaryVASS.walk?]
  | cons a w ih =>
    simp only [OrdinaryVASS.walk?,List.any_eq_true,Bool.and_eq_true,beq_iff_eq,effectEq_correct,ih]
    constructor
    · rintro ⟨e,he,⟨es,ea⟩,tail⟩
      cases e with
      | mk p' m b =>
        cases es
        cases ea
        exact .cons he tail
    · intro h
      cases h with
      | @cons _ r _ _ _ he tail => exact ⟨⟨p,r,a⟩,he,⟨rfl,rfl⟩,tail⟩

def boundedWords (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | b+1 => [] :: alphabet.flatMap (fun a => (boundedWords alphabet b).map (List.cons a))

theorem boundedWords_correct (alphabet : List α) (b : Nat) (w : List α) :
    w ∈ boundedWords alphabet b ↔ w.length ≤ b ∧ ∀ x ∈ w, x ∈ alphabet := by
  induction b generalizing w with
  | zero =>
    cases w with
    | nil => simp [boundedWords]
    | cons a w => simp [boundedWords]
  | succ b ih =>
    cases w with
    | nil => simp [boundedWords]
    | cons a w =>
      simp only [boundedWords,List.mem_cons,List.cons_ne_nil,false_or,List.mem_flatMap,List.mem_map]
      constructor
      · rintro ⟨z,hz,u,hu,eq⟩
        obtain ⟨eqHead,eqTail⟩ := List.cons.inj eq
        subst z
        subst u
        obtain ⟨len,hm⟩ := (ih w).mp hu
        refine ⟨Nat.succ_le_succ len,fun v hv => ?_⟩
        rcases hv with rfl | ht
        · exact hz
        · exact hm v ht
      · rintro ⟨len,mem⟩
        exact ⟨a,mem a (.inl rfl),w,(ih _).mpr ⟨Nat.le_of_succ_le_succ len,
          fun x hx => mem x (.inr hx)⟩,rfl⟩

theorem OrdinaryVASS.walk_symbols (V : OrdinaryVASS d) {p q : Fin V.states} {w : List (Effect d)}
    (walk : EffectWalk V.edge p q w) :
    ∀ a ∈ w, a ∈ V.edges.map Edge.update := by
  induction walk with
  | nil => simp
  | @cons p r a q w he tail ih =>
    intro b hb
    rcases List.mem_cons.mp hb with eq | hb
    · subst b
      exact List.mem_map.mpr ⟨⟨p,r,a⟩,he,rfl⟩
    · exact ih b hb

def OrdinaryVASS.shortCycles (V : OrdinaryVASS d) : List (Fin V.states × List (Effect d)) :=
  (List.finRange V.states).flatMap fun p =>
    ((boundedWords (V.edges.map Edge.update) V.states).filter (V.walk? p p)).map fun w => (p,w)

theorem OrdinaryVASS.shortCycles_correct (V : OrdinaryVASS d) (p : Fin V.states)
    (w : List (Effect d)) :
    (p,w) ∈ V.shortCycles ↔ w.length ≤ V.states ∧ EffectWalk V.edge p p w := by
  unfold OrdinaryVASS.shortCycles
  constructor
  · intro h
    obtain ⟨q,_,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp hm
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨hw,check⟩ := List.mem_filter.mp hz
    exact ⟨(boundedWords_correct .. |>.mp hw).1,(V.walk_correct ..).mp check⟩
  · rintro ⟨short,valid⟩
    apply List.mem_flatMap.mpr
    refine ⟨p,List.mem_finRange _,List.mem_map.mpr ⟨w,?_,rfl⟩⟩
    exact List.mem_filter.mpr ⟨(boundedWords_correct ..).mpr ⟨short,V.walk_symbols valid⟩,
      (V.walk_correct ..).mpr valid⟩

def cycleEffects (cs : List (Q × List (Effect d))) :
    Fin cs.length → Effect d := fun j => wordEffect (cs[j.val]'j.isLt).2

def OrdinaryVASS.generators (V : OrdinaryVASS d) : Fin V.shortCycles.length → Effect d :=
  cycleEffects V.shortCycles

private theorem generator_of_short (V : OrdinaryVASS d) (p : Fin V.states) (w : List (Effect d))
    (short : w.length ≤ V.states) (h : EffectWalk V.edge p p w) :
    IntegerEffectSpan V.generators (wordEffect w) := by
  have mem := (V.shortCycles_correct p w).mpr ⟨short,h⟩
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp mem
  refine ⟨unitCoeff ⟨i,hi⟩ 1,?_⟩
  rw [weightedEffect_unit]
  funext j
  simp [OrdinaryVASS.generators,cycleEffects,eq]

theorem OrdinaryVASS.closed_span (V : OrdinaryVASS d) (p : Fin V.states) (w : List (Effect d))
    (h : EffectWalk V.edge p p w) : IntegerEffectSpan V.generators (wordEffect w) := by
  obtain ⟨pieces,eq,each⟩ := short_cycles_generate h
  rw [← eq]
  clear h eq
  induction pieces with
  | nil => exact ⟨fun _ => 0,weightedEffect_zero _⟩
  | cons a pieces ih =>
    obtain ⟨size,v,hv⟩ := each a (by simp)
    rw [List.flatten_cons,wordEffect_append]
    exact (generator_of_short V v a size hv).add (ih (fun z hz => each z (List.mem_cons_of_mem _ hz)))

theorem local_tour_prepend {E : Q → Q → Effect d → Prop} {o : Q} {c₁ c₂ : Effect d}
    {h : Effect d} {H : Fin k → Effect d}
    (head : TourEffectTail E o (fun _ : Fin 1 => h) c₁) (tail : TourEffectTail E o H c₂) :
    TourEffectTail E o (Fin.cases h H) (addEffect c₁ c₂) := by
  intro u v hu hv
  obtain ⟨N₁,f₁⟩ := head (fun _ => u 0) (fun _ => v 0) (fun _ => hu _) (fun _ => hv _)
  obtain ⟨N₂,f₂⟩ := tail (fun i => u i.succ) (fun i => v i.succ) (fun i => hu _) (fun i => hv _)
  refine ⟨max N₁ N₂,fun n hn => ?_⟩
  obtain ⟨word₁,w₁,eq₁⟩ := f₁ n (Nat.le_trans (Nat.le_max_left ..) hn)
  obtain ⟨word₂,w₂,eq₂⟩ := f₂ n (Nat.le_trans (Nat.le_max_right ..) hn)
  refine ⟨word₁++word₂,w₁.append w₂,?_⟩
  rw [wordEffect_append,eq₁,eq₂]
  funext j
  simp only [addEffect,weightedEffect,List.ofFn_succ,List.ofFn_zero,List.sum_cons,List.sum_nil,
    Fin.cases_zero,Fin.cases_succ,Int.add_zero]
  omega

theorem finite_cycle_tour {E : Q → Q → Effect d → Prop} (o : Q)
    (connects : ∀ p q, ∃ w, EffectWalk E p q w)
    (cs : List (Q × List (Effect d))) (closed : ∀ c ∈ cs, EffectWalk E c.1 c.1 c.2) :
    ∃ c, TourEffectTail E o (cycleEffects cs) c := by
  induction cs with
  | nil =>
    refine ⟨fun _ => 0,fun u v _ _ => ⟨0,fun _ _ => ⟨[],.nil,?_⟩⟩⟩
    funext j
    simp [cycleEffects,wordEffect,addEffect,weightedEffect]
  | cons a cs ih =>
    obtain ⟨tail,hTail⟩ := ih (fun c hc => closed c (List.mem_cons_of_mem _ hc))
    obtain ⟨u,pre⟩ := connects o a.1
    obtain ⟨v,post⟩ := connects a.1 o
    have head := (TourEffectTail.single (closed a (by simp))).connect pre post
    obtain h := local_tour_prepend head hTail
    have eq : Fin.cases (wordEffect a.2) (cycleEffects cs) = cycleEffects (a::cs) := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j
      · rfl
      · rfl
    exact ⟨addEffect (addEffect (wordEffect u) (addEffect (fun _ => 0) (wordEffect v))) tail,eq ▸ h⟩

theorem OrdinaryVASS.generator_tour (V : OrdinaryVASS d) (o : Fin V.states)
    (connects : ∀ p q, ∃ w, EffectWalk V.edge p q w) :
    ∃ offset, TourEffectTail V.edge o V.generators offset ∧ IntegerEffectSpan V.generators offset := by
  obtain ⟨offset,tour⟩ := finite_cycle_tour o connects V.shortCycles (fun c hc =>
    ((V.shortCycles_correct c.1 c.2).mp hc).2)
  exact ⟨offset,tour,tour.offset_in_span (fun w hw => V.closed_span o w hw)⟩

end AckermannBVASS
