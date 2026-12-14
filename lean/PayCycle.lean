import CommonAnchor
namespace AckermannBVASS.Joint
open Eliminate

variable (V : OrdinaryVASS d) (p : Fin V.states)

structure Paid (V : OrdinaryVASS d) (p : Fin V.states) (a b : Effect d) where
  count : Nat
  pos : 0 < count
  word : List (Effect d)
  walk : EffectWalk V.edge p p word
  effect : wordEffect word = addEffect b (scaleEffect count a)

def pay {a b : Effect d} (h : TailEffect V.edge p V.generators a)
    (ok : InEffectLattice V.generators b) : Paid V p a b := by
  let test := fun k w => effectEq (wordEffect w) (addEffect b (scaleEffect (k+1) a))
  let find := fun n k => (words V p p n).any (test k)
  have ex : ∃ n, (List.range (n+1)).any (find n) = true := by
    obtain ⟨k,t⟩ := h b ok
    obtain ⟨w,g,e⟩ := t (k+1) (by omega)
    refine ⟨max k w.length,List.any_eq_true.mpr ⟨k,List.mem_range.mpr (by omega),
      List.any_eq_true.mpr ⟨w,(words_spec ..).mpr ⟨by omega,g⟩,(effectEq_correct ..).mpr e⟩⟩⟩
  let n := seek _ ex
  let k := pick _ _ (List.any_eq_true.mp n.property)
  let w := pick _ _ (List.any_eq_true.mp k.property.2)
  exact ⟨k.val+1,Nat.zero_lt_succ _,w.val,((words_spec ..).mp w.property.1).2,
    (effectEq_correct ..).mp w.property.2⟩

def gain (u v : Vec d) : Effect d := fun j => (v j : Int) - u j

theorem Paid.transfer {V : OrdinaryVASS d} {p : Fin V.states} {u v : Vec d}
    (C : Paid V p (gain u v) (fun _ => 0)) (z : Vec d) (big : ∀ j, wordMagnitude C.word ≤ z j)
    (k : Nat) (div : C.count ∣ k) :
    Executes V.edge p p (add z (nsmul k u)) (add z (nsmul k v)) := by
  have one : Executes V.edge p p (add z (nsmul C.count u)) (add z (nsmul C.count v)) := by
    have t := trace_from_wordMagnitude C.word (intVec (add z (nsmul C.count u)))
      (fun j => Int.ofNat_le.mpr (Nat.le_trans (big j) (Nat.le_add_right ..)))
    refine ⟨_,C.walk,?_⟩
    have e : intVec (add z (nsmul C.count v)) =
        addEffect (intVec (add z (nsmul C.count u))) (wordEffect C.word) := by
      rw [C.effect]
      funext j
      simp only [intVec,add,nsmul,addEffect,scaleEffect,gain,Int.natCast_add,
        Int.natCast_mul,Int.mul_sub]
      omega
    rw [e]; exact t
  obtain ⟨l,rfl⟩ := div
  induction l with
  | zero =>
    rw [Nat.mul_zero,show nsmul 0 u = nsmul 0 v by funext j; simp [nsmul]]
    exact ⟨_,.nil,.nil (fun _ => Int.natCast_nonneg _)⟩
  | succ l ih =>
    have start (x : Vec d) : add z (nsmul (C.count*(l+1)) x) =
        add (add z (nsmul (C.count*l) x)) (nsmul C.count x) := by
      funext j; simp [add,nsmul,Nat.mul_succ,Nat.add_mul,Nat.add_assoc]
    have swap (x : Vec d) : add (add z (nsmul (C.count*l) v)) (nsmul C.count x) =
        add (add z (nsmul C.count x)) (nsmul (C.count*l) v) := by
      funext j; simp only [add]; omega
    rw [start,start,swap v]
    apply (ih.translate (nsmul C.count u)).append
    rw [swap]
    exact one.translate _
end AckermannBVASS.Joint
