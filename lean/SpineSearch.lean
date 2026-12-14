import GraphRadius
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows LinearBVASS Inventory Executable
variable {T : Table D d q} {solve : Unary.Solver D d} {p r : Fin q} {w : List (Effect d)}

variable {H : Fin m → Effect d} {a b : Effect d}
theorem short_offset (bank : CycleBank (short T k₀) p H a)
    (lat : InEffectLattice H a) (ok : InEffectLattice H b)
    (h : bank.threshold (edgeMagnitude b) ≤ k) :
    ∃ w, w.length ≤ bank.cost k ∧ EffectWalk (short T k₀) p p w ∧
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


theorem payment_hit (ht : TableSize s T) (pos : 0 < m₀)
    (tail : TailEffect (Tail.edge T) p H a) (lat : InEffectLattice H b)
    (walk : EffectWalk (Executable.graph solve T k).edge p p w)
    (eff : wordEffect w = addEffect b (scaleEffect n a))
    (np : 0 < n) (div : m₀ ∣ n) (nk : n ≤ k) (len : w.length ≤ k) :
    let P := payment solve a b m₀ pos tail lat
    P.k ≤ k ∧ P.n ≤ k ∧ wordMagnitude P.word ≤ k*(d*(s+k)) := by
  let list := fun k => Joint.words (Executable.graph solve T k) p p k
  let test := fun n w => effectEq (wordEffect w) (addEffect b (scaleEffect n a))
  let find := fun k n => decide (0 < n ∧ m₀ ∣ n) && (list k).any (test n)
  let good := fun k => (List.range (k+1)).any (find k)
  have hit : good k = true :=
    List.any_eq_true.mpr ⟨n,List.mem_range.mpr (by omega),
      Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨np,div⟩,List.any_eq_true.mpr
        ⟨w,(Joint.words_spec ..).mpr ⟨len,walk⟩,(effectEq_correct ..).mpr eff⟩⟩⟩
  let i := Joint.seek good ⟨_,hit⟩
  let j := Joint.pick _ _ (List.any_eq_true.mp i.property)
  let v := Joint.pick _ _ (List.any_eq_true.mp (Bool.and_eq_true_iff.mp j.property.2).2)
  have le : i.val ≤ k := seek_le good _ hit
  have l : j.val < i.val+1 := List.mem_range.mp j.property.1
  obtain ⟨h₁,h₂⟩ := (Joint.words_spec ..).mp v.property.1
  have vl := Nat.le_trans h₁ le
  refine ⟨le,show j.val ≤ k by omega,Nat.le_trans (graph_word_weight ht h₂) ?_⟩
  width_mono

theorem return_hit {x u z : Vec d} (pos : 0 < m₀)
    (base : Reach (system T) p x)
    (ex : ∃ N, ∀ M ≥ N, ∃ z, (∀ j, B ≤ z j) ∧ Reach (system T) p z ∧
      Executes (Tail.edge T) p p z (add x (nsmul M u)))
    (big : ∀ j, B ≤ z j) (small : norm z ≤ k)
    (rx : Height.small (system T) k p x) (rz : Height.small (system T) k p z)
    (walk : EffectWalk (Executable.graph solve T k).edge p p w)
    (tr : AckermannBVASS.Trace (intVec z) w (intVec (add x (nsmul n u))))
    (np : 2 ≤ n) (div : m₀ ∣ n) (nk : n ≤ k) (len : w.length ≤ k) :
    let ret := returnAt solve x u m₀ B pos base ex
    ret.k ≤ k ∧ ret.M ≤ k := by
  let test := fun k M (z : Vec d) => decide (2 ≤ M ∧ m₀ ∣ M ∧ ∀ j, B ≤ z j) &&
    rootsAt solve T p x k && rootsAt solve T p z k &&
    Joint.runs (Executable.graph solve T k) p p z (add x (nsmul M u)) k
  let find := fun k M => (boxVectors k d).any (test k M)
  let good := fun k => (List.range (k+1)).any (find k)
  have hit : good k = true := by
    refine List.any_eq_true.mpr ⟨n,List.mem_range.mpr (by omega),List.any_eq_true.mpr
      ⟨z,(boxVectors_correct ..).mpr (fun j => Nat.le_trans (norm_covers z j) small),?_⟩⟩
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,Joint.runs_spec (Executable.graph solve T _) p p,
      roots_spec]
    exact ⟨⟨⟨⟨np,div,big⟩,rx⟩,rz⟩,w,len,walk,tr⟩
  let i := Joint.seek good ⟨_,hit⟩
  let j := Joint.pick _ _ (List.any_eq_true.mp i.property)
  have le : i.val ≤ k := seek_le good _ hit
  have l : j.val < i.val+1 := List.mem_range.mp j.property.1
  exact ⟨le,show j.val ≤ k by omega⟩
end AckermannBVASS.Joint.Effective.Geometric
