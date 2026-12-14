import ShortBridge
import SearchRadius
import BridgeSearch
import ShallowCost
namespace AckermannBVASS.Joint
open LinearBVASS PlaneRank UnaryPrune Eliminate

theorem crossing_test {V : OrdinaryVASS d} {p q : Fin V.states} {x y u v : Vec d}
    (a B : Nat) (pos : 0 < a) (ex : ∃ N : Nat, ∀ k ≥ N, ∃ z : Vec d,
    Executes V.edge p p (add x (nsmul k u)) z ∧ (∀ j, B ≤ z j) ∧
    Executes V.edge p q z (add y (nsmul k v)))
    (k : Nat) (hp : 0 < k) (dv : a ∣ k) (z : Vec d) (big : ∀ j, B ≤ z j)
    (l : Short.Run V.edge p p (add x (nsmul k u)) z R)
    (r : Short.Run V.edge p q z (add y (nsmul k v)) S) :
    (findCrossing (V := V) a B pos ex).size ≤ k + norm z + R + S := by
  let test := fun n k (z : Vec d) => decide (0 < k ∧ a ∣ k ∧ ∀ j, B ≤ z j) &&
    runs V p p (add x (nsmul k u)) z n && runs V p q z (add y (nsmul k v)) n
  let find := fun n k => (boxVectors n d).any (test n k)
  let f := fun n => (List.range (n+1)).any (find n)
  let t := k + norm z + R + S
  have hit : f t = true := by
    obtain ⟨w,l,g,e⟩ := l
    obtain ⟨v',r,h,b⟩ := r
    refine List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by unfold t; omega),
      List.any_eq_true.mpr ⟨z,(boxVectors_correct ..).mpr (fun j => by
        have := norm_covers z j; unfold t; omega),?_⟩⟩
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true
      ⟨hp,dv,big⟩,(runs_spec ..).mpr ⟨w,by unfold t; omega,g,e⟩⟩,
      (runs_spec ..).mpr ⟨v',by unfold t; omega,h,b⟩⟩
  let n := seek f ⟨_,hit⟩
  let j := pick _ _ (List.any_eq_true.mp n.property)
  have le : n.val ≤ t := seek_le f _ hit
  exact Nat.le_trans (Nat.le_of_lt_succ (List.mem_range.mp j.property.1)) le

def crossingStart {V : OrdinaryVASS d} {p : Fin V.states} {w : Effect d}
    (b : CycleBank V.edge p V.generators w) (M s : Nat) :=
  reachCost V M + reachCost V.reversed M + b.threshold (d * (s + overhead V M))

theorem entrance_norm {V : OrdinaryVASS d} {p : Fin V.states} {x z : Vec d}
    (h : Short.Run V.edge p p x z R) : norm z ≤ norm x + R*W V := by
  obtain ⟨w,l,g,t⟩ := h
  have u := Nat.le_trans (mass_le g) (Nat.mul_le_mul_right (W V) l)
  apply norm_upper
  intro j
  have e := congrFun t.output j
  have := wordEffect_abs_le w j
  have := norm_covers x j
  simp only [intVec,addEffect] at e
  omega

theorem shift_along (i : Fin d → Fin n) (L : LinearChart n) (N k : Nat) :
    add (project i (L.advance N).1) (nsmul k (project i (periodSum L.2))) =
      project i (along L (N+k)) := by
  funext j
  simp [project,LinearChart.advance,add,nsmul,along,Nat.add_mul,Nat.add_assoc]

theorem crossing_size {V : OrdinaryVASS d} {p q : Fin V.states} {i j : Fin d → Fin n}
    {L : LinearChart n} (good : Open V p q i j L ret)
    (b : CycleBank V.edge p V.generators (delta i j (periodSum L.2)))
    (N a B : Nat) (pos : 0 < a)
    (ex : ∃ t : Nat, ∀ k ≥ t, ∃ z : Vec d,
      Executes V.edge p p (add (project i (L.advance N).1) (nsmul k (project i (periodSum L.2)))) z ∧
      (∀ j, B ≤ z j) ∧ Executes V.edge p q z
        (add (project j (L.advance N).1) (nsmul k (project j (periodSum L.2)))) ) :
    let M := B+b.buffer
    let k := a*(crossingStart b M (norm L.1)+1)
    (findCrossing (V := V) a B pos ex).size ≤
      k+(norm (project i (along L (N+k)))+reachSize V M*W V)+reachSize V M+
      (b.cost (N+k)+reachSize V.reversed M) := by
  intro M k
  have ge : crossingStart b M (norm L.1)+1 ≤ k := by
    simpa [k] using Nat.mul_le_mul_right (crossingStart b M (norm L.1)+1) pos
  have t : crossingStart b M (norm L.1) ≤ N+k := by omega
  obtain ⟨z,h,u,v⟩ := split_bridge good b (N+k) M (Nat.le_add_left ..) t
  have g := entrance_norm u
  rw [← shift_along] at u v
  apply Nat.le_trans (crossing_test a B pos ex k (by omega) ⟨_,rfl⟩ z
    (fun j => Nat.le_trans (Nat.le_add_right ..) (h j)) u v)
  omega
end AckermannBVASS.Joint
