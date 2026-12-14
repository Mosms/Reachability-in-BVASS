import SearchRadius
import ColourCost
namespace AckermannBVASS.Joint
open LinearBVASS PlaneRank Eliminate
variable {V : OrdinaryVASS d} {p : Fin V.states} {a b : Effect d}

theorem payment_test (tails : TailEffect V.edge p V.generators a)
    (ok : InEffectLattice V.generators b) (walk : EffectWalk V.edge p p w)
    (eff : wordEffect w = addEffect b (scaleEffect (k+1) a)) :
    (pay V p tails ok).count ≤ max k w.length+1 ∧
    (pay V p tails ok).word.length ≤ max k w.length := by
  let test := fun i u => effectEq (wordEffect u) (addEffect b (scaleEffect (i+1) a))
  let find := fun n i => (words V p p n).any (test i)
  let good := fun n => (List.range (n+1)).any (find n)
  have hit : good (max k w.length) = true :=
    List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨w,(words_spec ..).mpr ⟨by omega,walk⟩,(effectEq_correct ..).mpr eff⟩⟩
  let n := seek good ⟨_,hit⟩
  let i := pick _ _ (List.any_eq_true.mp n.property)
  let u := pick _ _ (List.any_eq_true.mp i.property.2)
  have le : n.val ≤ max k w.length := seek_le good _ hit
  have l : i.val < n.val+1 := List.mem_range.mp i.property.1
  have m : u.val.length ≤ n.val := ((words_spec ..).mp u.property.1).1
  change i.val+1 ≤ _ ∧ u.val.length ≤ _
  omega

theorem tail_word (bank : CycleBank V.edge p V.generators a)
    (lat : InEffectLattice V.generators a) (ok : InEffectLattice V.generators b)
    (h : bank.threshold (edgeMagnitude b) ≤ k) :
    ∃ w, w.length ≤ bank.cost k ∧ EffectWalk V.edge p p w ∧
      wordEffect w = addEffect b (scaleEffect k a) := by
  let f := addEffect b (scaleEffect k a)
  let x : Vec d := fun j => bank.buffer+(f j).natAbs
  let y : Vec d := fun j => ((x j : Int)+f j).toNat
  have high (j) : bank.buffer ≤ y j := by unfold y x; omega
  have e : intVec y = addEffect (intVec x) f := by
    funext j
    simp only [y,x,intVec,addEffect]; omega
  obtain ⟨w,l,g,t⟩ := bank.short_tail lat b ok (Nat.le_refl _) k h x y
    (fun _ => Nat.le_add_right ..) high e
  refine ⟨w,l,g,?_⟩
  funext j
  have := congrFun (t.output.symm.trans e) j
  exact Int.add_left_cancel this

theorem thresh_start (bank : CycleBank V.edge p V.generators a) (D : Nat) :
    bank.threshold D ≤ startAt bank D := by
  unfold startAt CycleBank.threshold
  apply Nat.le_trans _ (Nat.le_add_left ..)
  cases d with
  | zero => simp
  | succ d =>
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    apply Nat.add_le_add_right
    rw [Nat.succ_mul]; omega

def paymentLimit (k s : Nat) := budget 2 k s*(s+1) + budget 2 k s*(budget 2 k s*(s+1)+1+1)+1

theorem payment_bound : ∃ k, ∀ {s d} {V : OrdinaryVASS d} {p : Fin V.states}
    {a b : Effect d} (tails : TailEffect V.edge p V.generators a)
    (ok : InEffectLattice V.generators b), Strong V → Strict V.generators a →
    d + PlaneRank.size V + edgeMagnitude a ≤ s → edgeMagnitude b ≤ s →
    (pay V p tails ok).count ≤ budget 2 k s ∧ (pay V p tails ok).word.length ≤ budget 2 k s := by
  obtain ⟨i,g⟩ := instance_bound
  have x : Elementary id (fun s : Nat => s) := initial fun _ => Nat.le_refl _
  have j : Elementary id (fun s => budget 2 i s) := ⟨_,fun _ => Nat.le_refl _⟩
  have lim : Elementary id (paymentLimit i) := by unfold paymentLimit; elem_nat
  obtain ⟨k,h⟩ := lim
  refine ⟨k,?_⟩
  intro s d V p a b tails ok conn strict v l
  obtain ⟨bank,r,u⟩ := small_bank p conn strict
  let z : Instance := ⟨_,_,_,_,bank,r,u⟩
  have le : budget 2 i z.input ≤ budget 2 i s := mono (Nat.le_refl _) (Nat.le_refl _) v
  let n := budget 2 i s*(s+1)
  have t : bank.threshold (edgeMagnitude b) ≤ n :=
    Nat.le_trans (thresh_start bank _) (Nat.le_trans (g z _).1
      (Nat.mul_le_mul le (Nat.succ_le_succ l)))
  obtain ⟨w,m,walk,e⟩ := tail_word bank strict.1.to_signed ok (Nat.le_succ_of_le t)
  have c : w.length ≤ budget 2 i s*(n+1+1) := Nat.le_trans m (Nat.le_trans
    (Nat.le_trans (Nat.le_add_left ..) (Nat.le_add_right ..) :
      bank.cost (n+1) ≤ pathCost bank (n+1))
    (Nat.le_trans (g z _).2 (Nat.mul_le_mul_right _ le)))
  obtain ⟨f,y⟩ := payment_test tails ok walk e
  have a' : n+budget 2 i s*(n+1+1)+1 ≤ budget 2 k s := h s
  exact ⟨by omega,by omega⟩
end AckermannBVASS.Joint

