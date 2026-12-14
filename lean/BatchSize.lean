import BridgeCost
namespace AckermannBVASS.Joint
open PlaneRank LinearBVASS UnaryPrune Eliminate

theorem links_len {V : OrdinaryVASS d} (p : Fin V.states) (c : Strong V) (ports : List (Fin V.states)) :
    (PortVisit.connectorWord (visits V p c ports)).length ≤ ports.length*(V.states+V.states) := by
  unfold PortVisit.connectorWord visits
  rw [List.flatMap_map]
  apply flat_bound
  intro t
  dsimp only
  rw [List.length_append]
  exact Nat.add_le_add (route V p t c).property.1 (route V t p c).property.1

def needSize (s : Nat) :=
  let M := s+(s+1)*(s*s)
  s+s*(s*s+M)+s*(s*(s+s)*s)+s*(s*s)+s*M+s*s

def paidSize (s b : Nat) := s+b*b+(b*s+0+s*(s+s)*s+b*(s*(s+(s+1)*(s*s))+s*s)+0+1+b*s)

theorem zero_weight : edgeMagnitude (fun _ : Fin d => (0 : Int)) = 0 := by
  induction d <;> simp_all [edgeMagnitude,List.ofFn_succ]

theorem FitsInput.up {A : List (Atom n)} {P : List (Vec n)} (h : FitsInput A P s) (le : s ≤ t) :
    FitsInput A P t :=
  ⟨fun a m => Nat.le_trans (h.graphs a m) le,Nat.le_trans h.length le,
    fun p m => Nat.le_trans (h.periods p m) le⟩

theorem batch_cost : ∃ k, ∀ {n s d N} {V : OrdinaryVASS d} {p q : Fin V.states}
    {i j : Fin d → Fin n} {L : LinearChart n} {ret} {r} (ok : Rank V r)
    (good : Open V p q i j L ret) (anchor : (atom V ok p q i j).test.holds (L.advance N).1)
    {w} (hs : Strict V.generators (surplus i j (mid L N) w)) (ports : List (Fin V.states)),
    FitsInput [atom V ok p q i j] L.2 s → norm L.1 ≤ s → N ≤ s →
    EffectWalk V.edge p q w → w.length ≤ s → ports.length ≤ s →
    (makeBatch ok good N anchor hs ports).val.colour.modulus ≤ budget 2 k s := by
  obtain ⟨u,payLim⟩ := payment_bound
  obtain ⟨v,cross⟩ := bridge_cost
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have y : Elementary id needSize := by unfold needSize; dsimp only; elem_nat
  obtain ⟨f,g⟩ := y
  let K := f+u
  have b : Elementary id (fun s => budget 2 K s) := ⟨_,fun _ => Nat.le_refl _⟩
  have z : Elementary id (fun s => paidSize s (budget 2 K s)) := by unfold paidSize; elem_nat
  obtain ⟨a,l⟩ := z
  refine ⟨a+v,?_⟩
  intro n s d N V p q i j L ret r ok good anchor w hs ports per base small walk len pl
  let M := s+(s+1)*(s*s)
  let vs := visits V p good.strong ports
  let con := PortVisit.connectorWord vs
  let drift := surplus i j (mid L N) w
  let dir := delta i j (periodSum L.2)
  let off := negEffect (addEffect (fun _ => 0) (wordEffect con))
  have ds : d+PlaneRank.size V ≤ s := per.graphs _ List.mem_cons_self
  have wt : W V ≤ s := by unfold PlaneRank.size at ds; omega
  have st : V.states ≤ s := by unfold PlaneRank.size at ds; omega
  have m : wordMagnitude w ≤ s*s := Nat.le_trans (mass_le walk) (Nat.mul_le_mul len wt)
  have c : wordMagnitude con ≤ s*(s+s)*s :=
    Nat.le_trans (mass_le (PortVisit.connectorWord_closed vs)) (Nat.mul_le_mul
      (Nat.le_trans (links_len p good.strong ports) (Nat.mul_le_mul pl (Nat.add_le_add st st))) wt)
  have e : edgeMagnitude off ≤ s*(s*(s+s)*s) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show d ≤ s by omega))
    apply edge_upper
    intro t; simp only [off,negEffect,addEffect,Int.zero_add,Int.natAbs_neg]
    exact Nat.le_trans (wordEffect_abs_le ..) c
  have high (t) : mid L N t ≤ M := Effective.Geometric.mid_bound per base small t
  have dr : edgeMagnitude drift ≤ s*(s*s+M) := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show d ≤ s by omega))
    apply edge_upper
    intro t
    have := wordEffect_abs_le w t
    have := high (i t)
    have := high (j t)
    unfold drift surplus pathReserve project; omega
  have direction : edgeMagnitude dir ≤ s*(s*s) := per.direction List.mem_cons_self
  have initial : edgeMagnitude (intVec (project i (mid L N))) ≤ s*M := by
    apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show d ≤ s by omega))
    apply edge_upper; exact fun t => high (i t)
  have t := g s
  change s+s*(s*s+M)+s*(s*(s+s)*s)+s*(s*s)+s*M+s*s ≤ budget 2 f s at t
  let A := pathBatchBuffer (project i (mid L N)) w
  have buf : A ≤ s*M+s*s := Nat.add_le_add initial m
  have zero : IntegerEffectSpan V.generators (fun _ => 0) := ⟨fun _ => 0,weightedEffect_zero _⟩
  have pay1 := payLim (p := p) (V := V) (a := drift) (b := off)
    (tail good.strong hs p) (zero.add (V.closed_span p _ (PortVisit.connectorWord_closed vs)) |>.neg |>.to_signed)
    good.strong hs (s := budget 2 f s) (by omega) (by omega)
  have pay2 := payLim (p := p) (V := V) (a := dir) (b := fun _ => 0)
    (tail good.strong good.strict p) ⟨[],by funext j; simp [wordEffect]⟩ good.strong good.strict
    (s := budget 2 f s) (by omega) (by rw [zero_weight]; omega)
  have le := grow 2 a s
  unfold budget; rw [iterate_add]
  dsimp only [makeBatch,allocate,funded]
  apply cross ok good (per.up le) (Nat.le_trans base le) N _ _ _ _ (Nat.le_trans small le)
  · exact Nat.le_trans (Nat.mul_le_mul pay1.1 pay2.1) (by
      have lim : paidSize s (budget 2 u (budget 2 f s)) ≤ budget 2 a s := by
        have h := l s; unfold K budget at h; dsimp only at h; rw [iterate_add] at h; exact h
      unfold paidSize at lim; omega)
  · have lim : paidSize s (budget 2 u (budget 2 f s)) ≤ budget 2 a s := by
      have h := l s; unfold K budget at h; dsimp only at h; rw [iterate_add] at h; exact h
    refine Nat.le_trans (Nat.add_le_add (Nat.succ_le_succ (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add_right (Nat.le_trans (mass_le (Paid.walk _))
        (Nat.mul_le_mul pay1.2 wt)) 0) c) (Nat.mul_le_mul pay1.1 buf)) (Nat.le_of_eq zero_weight)))
      (Nat.le_trans (mass_le (Paid.walk _)) (Nat.mul_le_mul pay2.2 wt))) ?_
    exact Nat.le_trans (Nat.le_add_left ..) lim
end AckermannBVASS.Joint
