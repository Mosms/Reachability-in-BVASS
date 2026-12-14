import AckermannBVASS.ReverseWalks
import AckermannBVASS.Ideals

namespace AckermannBVASS

variable {Q : Type u} {d : Nat}

def Ideal.shift (b : Ideal d) (e : Effect d) : Ideal d :=
  fun j => (b j).map (fun n => ((n : Int)+e j).toNat)

theorem Ideal.shift_holds_of_step {b : Ideal d} {e : Effect d} {x y : Vec d}
    (start : b.holds x) (app : intVec y = addEffect (intVec x) e) : (b.shift e).holds y := by
  intro j c hc
  cases h : b j with
  | none => simp [Ideal.shift,h] at hc
  | some n =>
    have cap := start j n h
    have ye := congrFun app j
    have eq : ((n : Int)+e j).toNat = c := by simpa [Ideal.shift,h] using hc
    simp only [intVec,addEffect] at ye
    omega

private theorem shift_candidate {b : Ideal d} {e : Effect d} {x z : Vec d}
    (atX : b.holds x) (enabled : ∀ j, 0 ≤ (x j : Int)+e j)
    (want : (b.shift e).holds z) :
    ∃ x' y', b.holds x' ∧ intVec y' = addEffect (intVec x') e ∧ dominates y' z := by
  let x' : Vec d := fun j => ((z j : Int)-e j).toNat
  let y' : Vec d := fun j => ((x' j : Int)+e j).toNat
  have writes (j : Fin d) : (z j : Int) ≤ (x' j : Int)+e j := by
    dsimp only [x']
    omega
  refine ⟨x',y',?_,?_,?_⟩
  · intro j f hf
    have low : (x j : Int)+e j ≥ 0 := enabled j
    have old := atX j f hf
    have cap := want j (((f : Int)+e j).toNat) (by simp [Ideal.shift,hf])
    dsimp only [x']
    omega
  · funext j
    have lo := writes j
    simp only [intVec,addEffect,y']
    omega
  · intro j
    have lo := writes j
    dsimp only [y']
    omega

theorem Ideal.no_new_finite {b c : Ideal d} (inc : ∀ x, b.holds x → c.holds x)
    {j : Fin d} {k : Nat} (finite : c j = some k) : ∃ n, b j = some n := by
  cases hb : b j with
  | some n => exact ⟨n,rfl⟩
  | none =>
    let a : Vec d := fun i => if i = j then k+1 else 0
    have ok : b.holds a := fun i f hf => by
      by_cases eq : i = j
      · subst i
        rw [hb] at hf
        cases hf
      · simp [a,eq]
    have bad := inc a ok j k finite
    simp [a] at bad
    omega

theorem Ideal.shift_no_new_finite {b c : Ideal d} (e : Effect d)
    (inc : ∀ x, (b.shift e).holds x → c.holds x)
    {j : Fin d} {k : Nat} (finite : c j = some k) : ∃ n, b j = some n := by
  obtain ⟨v,hv⟩ := Ideal.no_new_finite inc finite
  cases hb : b j with
  | none => simp [Ideal.shift,hb] at hv
  | some n => exact ⟨n,rfl⟩

/-- A finite presentation of an edge-closed downward domain. The global
    bound applies to the finite entries in every displayed ideal. -/
structure ClosedIdealDomain (E : Q → Q → Effect d → Prop) where
  atState : Q → List (Ideal d)
  bound : Nat
  bounded : ∀ p b, b ∈ atState p → ∀ j k, b j = some k → k ≤ bound
  closed : ∀ p q b, b ∈ atState p → ∀ e, E p q e → ∀ x y : Vec d,
    b.holds x → intVec y = addEffect (intVec x) e → ∃ c ∈ atState q, c.holds y

theorem ClosedIdealDomain.step {E : Q → Q → Effect d → Prop} (D : ClosedIdealDomain E)
    {p q : Q} {b : Ideal d} (mem : b ∈ D.atState p)
    {e : Effect d} (edge : E p q e) (x : Vec d) (hx : b.holds x)
    (enabled : ∀ j, 0 ≤ addEffect (intVec x) e j) :
    ∃ c ∈ D.atState q, ∀ y, (b.shift e).holds y → c.holds y := by
  apply Ideal.contained_in_one
  intro z hz
  obtain ⟨u,y,hs,eq,hd⟩ := shift_candidate hx enabled hz
  obtain ⟨c,hc,hy⟩ := D.closed p q b mem e edge u y hs eq
  exact ⟨c,hc,Ideal.downward hy hd⟩

def boundedCounter (j : Fin d) (B : Nat) (x : Vec d) (w : List (Effect d)) : Prop :=
  ∀ u v, w = u++v → (x j : Int)+wordEffect u j ≤ (B : Int)

theorem boundedCounter.cons (j : Fin d) (B : Nat) (x y : Vec d) (e : Effect d)
    (eq : intVec y = addEffect (intVec x) e) (hx : x j ≤ B) {w : List (Effect d)}
    (bound : boundedCounter j B y w) : boundedCounter j B x (e::w) := by
  intro u v same
  cases u with
  | nil => simpa [wordEffect] using Int.ofNat_le.mpr hx
  | cons a u =>
    obtain ⟨h₁,h₂⟩ := List.cons.inj same
    have atU := bound u v h₂
    have upd := congrFun eq j
    simp only [intVec,addEffect] at upd
    rw [← h₁,wordEffect_cons]
    simp only [addEffect]
    omega

/-- Along an enabled walk in a closed ideal domain, any finite coordinate
    in the final ideal was already finite and stayed within the global bound. -/
theorem ClosedIdealDomain.walk {E : Q → Q → Effect d → Prop} (D : ClosedIdealDomain E)
    {p q : Q} {w : List (Effect d)} (walk : EffectWalk E p q w)
    {x y : Vec d} (run : Trace (intVec x) w (intVec y))
    (b : Ideal d) (mem : b ∈ D.atState p) (hx : b.holds x) :
    ∃ c ∈ D.atState q, c.holds y ∧ ∀ j k, c j = some k →
      (∃ f, b j = some f) ∧ boundedCounter j D.bound x w := by
  induction walk generalizing x y b with
  | nil =>
    have eq' : intVec y = intVec x := by
      funext j
      simpa [wordEffect,addEffect] using congrFun run.output j
    have eq := intVec_injective eq'
    subst y
    refine ⟨b,mem,hx,fun j k finite => ⟨⟨k,finite⟩,?_⟩⟩
    intro u v empty
    have hu : u = [] := (List.append_eq_nil_iff.mp empty.symm).1
    subst u
    have h := Nat.le_trans (hx j k finite) (D.bounded _ b mem j k finite)
    simpa [wordEffect] using Int.ofNat_le.mpr h
  | @cons p mid e q w edge _ ih =>
    cases run with
    | cons _ tail =>
      let m : Vec d := fun j => (addEffect (intVec x) e j).toNat
      have go : intVec m = addEffect (intVec x) e := by
        funext j
        exact Int.toNat_of_nonneg (tail.start_nonneg j)
      obtain ⟨b',hm,inc⟩ := D.step mem edge x hx tail.start_nonneg
      have hm' : b'.holds m := inc m (Ideal.shift_holds_of_step hx go)
      obtain ⟨c,hc,hy,finite⟩ := ih (go.symm ▸ tail) b' hm hm'
      refine ⟨c,hc,hy,fun j k kfin => ?_⟩
      obtain ⟨⟨f,hf⟩,hb⟩ := finite j k kfin
      obtain ⟨n,hn⟩ := Ideal.shift_no_new_finite e inc hf
      exact ⟨⟨n,hn⟩,boundedCounter.cons j D.bound x m e go
        (Nat.le_trans (hx j n hn) (D.bounded _ b mem j n hn)) hb⟩

theorem ClosedIdealDomain.walk_bounded {E : Q → Q → Effect d → Prop} (D : ClosedIdealDomain E)
    (neverTop : ∀ p b, b ∈ D.atState p → ∃ j k, b j = some k)
    {p q : Q} {w : List (Effect d)} (walk : EffectWalk E p q w)
    {x y : Vec d} (run : Trace (intVec x) w (intVec y))
    (start : ∃ b ∈ D.atState p, b.holds x) :
    ∃ j, boundedCounter j D.bound x w := by
  obtain ⟨b,mem,hx⟩ := start
  obtain ⟨c,hc,_,bound⟩ := D.walk walk run b mem hx
  obtain ⟨j,k,finite⟩ := neverTop _ c hc
  exact ⟨j,(bound j k finite).2⟩

end AckermannBVASS
