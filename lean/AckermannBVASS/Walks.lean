import AckermannBVASS.BalancedCycles
import AckermannBVASS.Contexts
import AckermannBVASS.UnaryReduction

namespace AckermannBVASS

/-- A control walk without the nonnegativity guard. -/
inductive EffectWalk (E : Q → Q → Effect d → Prop) : Q → Q → List (Effect d) → Prop where
  | nil : EffectWalk E p p []
  | cons : E p q a → EffectWalk E q r w → EffectWalk E p r (a::w)

theorem EffectWalk.append {E : Q → Q → Effect d → Prop}
    (h : EffectWalk E p q u) (tail : EffectWalk E q r v) : EffectWalk E p r (u++v) := by
  induction h with
  | nil => exact tail
  | cons edge _ ih => exact .cons edge (ih tail)

def Executes (E : Q → Q → Effect d → Prop) (p q : Q) (x y : Vec d) : Prop :=
  ∃ w, EffectWalk E p q w ∧ Trace (intVec x) w (intVec y)

theorem Executes.append {E : Q → Q → Effect d → Prop}
    (a : Executes E p q x y) (b : Executes E q r y z) : Executes E p r x z := by
  obtain ⟨u,wu,tu⟩ := a
  obtain ⟨v,wv,tv⟩ := b
  exact ⟨u++v,wu.append wv,tu.append tv⟩

theorem Executes.translate {E : Q → Q → Effect d → Prop}
    (a : Executes E p q x y) (extra : Vec d) :
    Executes E p q (add x extra) (add y extra) := by
  obtain ⟨u,w,t⟩ := a
  have h (x : Vec d) : intVec (add x extra) = addEffect (intVec x) (intVec extra) := by
    funext j
    exact Int.natCast_add ..
  refine ⟨u,w,?_⟩
  rw [h,h]
  exact t.translate (fun j => Int.natCast_nonneg (extra j))

theorem EffectWalk.roundWord_closed {E : Q → Q → Effect d → Prop} (N t : Nat)
    (cs : List (CycleCopies d)) (all : ∀ c ∈ cs, EffectWalk E o o c.word) :
    EffectWalk E o o (roundWord N t cs) := by
  induction cs with
  | nil => exact .nil
  | cons c cs ih =>
    have tail := ih (fun a ha => all a (by simp [ha]))
    change EffectWalk E o o ((if c.fires N t then c.word else []) ++ roundWord N t cs)
    split
    · exact (all c (by simp)).append tail
    · exact tail

theorem EffectWalk.balancedWord_closed {E : Q → Q → Effect d → Prop} (N t : Nat)
    (cs : List (CycleCopies d)) (all : ∀ c ∈ cs, EffectWalk E o o c.word) :
    EffectWalk E o o (balancedWord N cs t) := by
  induction t with
  | zero => exact .nil
  | succ t ih => exact ih.append (EffectWalk.roundWord_closed N t cs all)

theorem executes_balanced_closed {E : Q → Q → Effect d → Prop} (cs : List (CycleCopies d))
    (A : Nat) (x y : Vec d) (all : ∀ c ∈ cs, EffectWalk E o o c.word)
    (safe : uniformDeficit A cs) (target : intVec y = addEffect (intVec x) (totalEffect cs))
    (hx : ∀ j, (A : Int)+2*effectBudget cs j ≤ (x j : Int))
    (hy : ∀ j, (A : Int)+2*effectBudget cs j ≤ (y j : Int)) :
    Executes E o o x y := by
  let N := (cs.map CycleCopies.copies).sum+1
  exact ⟨balancedWord N cs N, EffectWalk.balancedWord_closed N N cs all,
    trace_balanced_cycles cs A (intVec x) (intVec y) safe target hx hy⟩

/-- A nonnegative intermediate effect vector represents exactly one natural vector. -/
private theorem intVec_of_nonnegative (x : Effect d) (h : ∀ j, 0 ≤ x j) :
    intVec (fun j => (x j).toNat) = x := by
  funext j
  exact Int.toNat_of_nonneg (h j)

theorem intVec_injective {x y : Vec d} (eq : intVec x = intVec y) : x = y := by
  funext j
  have h := congrFun eq j
  change (x j : Int) = (y j : Int) at h
  omega

theorem Trace.start_nonneg {x y : Effect d} {w : List (Effect d)}
    (h : Trace x w y) : ∀ j, 0 ≤ x j := by
  cases h with
  | nil hz => exact hz
  | cons hz _ => exact hz

theorem Context.executes_iff {S : System Q d} {p q : Q} {x y : Vec d} :
    Context S p x q y ↔ Executes (SpineEdge S) p q x y := by
  constructor
  · intro h
    induction h with
    | hole => exact ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
    | cons edge eq _ ih =>
      obtain ⟨w,hwalk,hw⟩ := ih
      have ee : intVec _ = addEffect (intVec _) _ := funext eq
      exact ⟨_,.cons edge hwalk,.cons (fun _ => Int.natCast_nonneg _) (ee ▸ hw)⟩
  · rintro ⟨w,walk,tr⟩
    induction walk generalizing x y with
    | nil =>
      have eq' : intVec y = intVec x := by
        funext j
        simpa [wordEffect,addEffect] using congrFun tr.output j
      have eq := intVec_injective eq'
      cases eq
      exact .hole
    | @cons p q a r w edge _ ih =>
      cases tr with
      | cons _ rest =>
        let v : Vec d := fun j => ((addEffect (intVec x) a) j).toNat
        have e : intVec v = addEffect (intVec x) a :=
          intVec_of_nonnegative _ rest.start_nonneg
        exact .cons edge (congrFun e) (ih (e.symm ▸ rest))

def OrdinaryVASS.edge (V : OrdinaryVASS d) (p q : Fin V.states) (a : Effect d) : Prop :=
  (⟨p,q,a⟩ : Edge (Fin V.states) d) ∈ V.edges

theorem OrdinaryVASS.path_executes_iff (V : OrdinaryVASS d) {p q : Fin V.states} {x y : Vec d} :
    Path V.graph p x q y ↔ Executes V.edge p q x y := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
    | @cons p q x y r z step _ ih =>
      obtain ⟨a,edge,eq⟩ := OrdinaryVASS.step_iff.mp step
      obtain ⟨w,hwalk,hw⟩ := ih
      have e : intVec y = addEffect (intVec x) a := by
        funext j
        have eq' := eq j
        simp [zero,sumList] at eq'
        simp only [intVec,addEffect]
        omega
      exact ⟨_,.cons edge hwalk,.cons (fun _ => Int.natCast_nonneg _) (e ▸ hw)⟩
  · rintro ⟨w,walk,tr⟩
    induction walk generalizing x y with
    | nil =>
      have eq' : intVec y = intVec x := by
        funext j
        simpa [wordEffect,addEffect] using congrFun tr.output j
      have eq := intVec_injective eq'
      cases eq
      exact .nil
    | @cons p q a r w edge _ ih =>
      cases tr with
      | cons _ rest =>
        let v : Vec d := fun j => ((addEffect (intVec x) a) j).toNat
        have e : intVec v = addEffect (intVec x) a :=
          intVec_of_nonnegative _ rest.start_nonneg
        have st : step V.graph p q x v := OrdinaryVASS.step_iff.mpr
          ⟨a,edge,fun j => by
            have ee := congrFun e j
            simp [intVec,addEffect] at ee
            simp [zero,sumList]
            omega⟩
        exact .cons st (ih (e.symm ▸ rest))

end AckermannBVASS
