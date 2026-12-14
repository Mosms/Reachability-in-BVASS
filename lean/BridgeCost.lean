import CrossingSize
import PaymentSize
namespace AckermannBVASS.Joint
open LinearBVASS PlaneRank UnaryPrune Eliminate

def radius (s u : Nat) := (2+s+(s+u+s*s)+s)^(12*2^s)+s
def startBound (s u : Nat) :=
  let R := radius s u
  (s+u+R*s)+(s+u+R*s)+u*(s*(s+(R*s+R*s))+1)
def crossingBound (s u : Nat) :=
  let R := radius s u
  let k := s*(startBound s u+1)
  k+(s+(s+k)*(s*s)+R*s)+R+(u*(s+k+1)+R)

theorem radius_le {V : OrdinaryVASS d} (hd : d ≤ s) (v : PlaneRank.size V ≤ s) (le : M ≤ s+u) :
    reachSize V M ≤ radius s u := by
  unfold PlaneRank.size at v
  have w : V.states*W V ≤ s*s := Nat.mul_le_mul (by omega) (by omega)
  have b := norm_upper (fun _ : Fin d => M+V.states*W V) (fun _ => Nat.le_refl _)
  unfold reachSize bound cutoff radius
  apply Nat.add_le_add _ (by omega)
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _)
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd)))

theorem period_bound {A : List (Atom n)} {P : List (Vec n)} (h : FitsInput A P s) (j) :
    periodSum P j ≤ s*s := by
  unfold periodSum monoidSum
  apply Effective.Geometric.total_fin h.length
  intro i; simp only [Nat.one_mul]
  exact Nat.le_trans (norm_covers _ _) (h.periods _ (List.get_mem _ i))

theorem bridge_cost : ∃ k, ∀ {s n d} {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
    {L : LinearChart n} {ret} {r} (ok : Rank V r), Open V p q i j L ret →
    FitsInput [atom V ok p q i j] L.2 s → norm L.1 ≤ s →
    ∀ (N a B : Nat) (pos : 0 < a)
    (ex : ∃ t : Nat, ∀ k ≥ t, ∃ z : Vec d,
      Executes V.edge p p (add (project i (L.advance N).1) (nsmul k (project i (periodSum L.2)))) z ∧
      (∀ j, B ≤ z j) ∧ Executes V.edge p q z
        (add (project j (L.advance N).1) (nsmul k (project j (periodSum L.2)))) ),
    N ≤ s → a ≤ s → B ≤ s → (findCrossing (V := V) a B pos ex).size ≤ budget 2 k s := by
  obtain ⟨i₀,g⟩ := instance_bound
  obtain ⟨j₀,h⟩ := Instance.buffer
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  obtain ⟨a₀,f⟩ := x.plus (x.times (x.times x))
  let K := a₀+(i₀+j₀)
  have u : Elementary id (fun s => budget 2 K s) := ⟨_,fun _ => Nat.le_refl _⟩
  have y : Elementary id (fun s => radius s (budget 2 K s)) := by unfold radius; elem_nat
  have w : Elementary id (fun s => startBound s (budget 2 K s)) := by
    unfold startBound; dsimp only; elem_nat
  have t : Elementary id (fun s => crossingBound s (budget 2 K s)) := by
    unfold crossingBound; dsimp only; elem_nat
  obtain ⟨j₁,e⟩ := t
  refine ⟨j₁,?_⟩
  intro s n d V p q i j L ret r ok good per base N a B pos ex small la lb
  obtain ⟨b,period,body⟩ := small_bank p good.strong good.strict
  let z : Instance := ⟨_,_,_,_,b,period,body⟩
  have vs : d+PlaneRank.size V ≤ s := per.graphs _ List.mem_cons_self
  have init : z.input ≤ budget 2 a₀ s :=
    Nat.le_trans (Nat.add_le_add vs (per.direction List.mem_cons_self)) (f s)
  let U := budget 2 K s
  have lim : budget 2 (i₀+j₀) z.input ≤ U := by
    unfold U K budget; rw [iterate_add (a := a₀)]; exact mono (Nat.le_refl _) (Nat.le_refl _) init
  have bnd : b.buffer ≤ U := Nat.le_trans (h z)
    (Nat.le_trans (mono (Nat.le_refl _) (Nat.le_add_left ..) (Nat.le_refl _)) lim)
  have up : budget 2 i₀ z.input ≤ U :=
    Nat.le_trans (mono (Nat.le_refl _) (Nat.le_add_right ..) (Nat.le_refl _)) lim
  let M := B+b.buffer
  let R := radius s U
  have v : PlaneRank.size V ≤ s := by omega
  have rev : PlaneRank.size V.reversed ≤ s := by
    unfold PlaneRank.size; rw [reverse_W]; simpa [PlaneRank.size,OrdinaryVASS.reversed] using v
  have left : reachSize V M ≤ R := radius_le (by omega) v (Nat.add_le_add lb bnd)
  have right : reachSize V.reversed M ≤ R := radius_le (by omega) rev (Nat.add_le_add lb bnd)
  have wt : W V ≤ s := by unfold PlaneRank.size at v; omega
  have wt' : W V.reversed ≤ s := by rw [reverse_W]; exact wt
  let D := d*(norm L.1+overhead V M)
  have dl : D ≤ s*(s+(R*s+R*s)) := Nat.mul_le_mul (by omega)
    (Nat.add_le_add base (Nat.add_le_add (Nat.mul_le_mul left wt) (Nat.mul_le_mul right wt')))
  have st : crossingStart b M (norm L.1) ≤ startBound s U :=
    Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add lb bnd) (Nat.mul_le_mul left wt))
      (Nat.add_le_add (Nat.add_le_add lb bnd) (Nat.mul_le_mul right wt')))
      (Nat.le_trans (thresh_start b D) (Nat.le_trans (g z D).1 (Nat.mul_le_mul up (Nat.succ_le_succ dl))))
  let k := a*(crossingStart b M (norm L.1)+1)
  have l : k ≤ s*(startBound s U+1) := Nat.mul_le_mul la (Nat.succ_le_succ st)
  have c : b.cost (N+k) ≤ U*(s+s*(startBound s U+1)+1) := Nat.le_trans
    (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..) : _ ≤ pathCost b (N+k))
    (Nat.le_trans (g z _).2 (Nat.mul_le_mul up (Nat.succ_le_succ (Nat.add_le_add small l))))
  have v' : norm (project i (along L (N+k))) ≤ s+(s+s*(startBound s U+1))*(s*s) :=
    norm_upper _ (fun t => Nat.add_le_add (Nat.le_trans (norm_covers _ (i t)) base)
      (Nat.mul_le_mul (Nat.add_le_add small l) (period_bound per _)))
  exact Nat.le_trans (crossing_size good b N a B pos ex)
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add l
      (Nat.add_le_add v' (Nat.mul_le_mul left wt))) left) (Nat.add_le_add c right)) (e s))
end AckermannBVASS.Joint
