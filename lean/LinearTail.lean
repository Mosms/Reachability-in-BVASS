import InventoryLength
namespace AckermannBVASS
open Joint.PlaneRank

theorem edge_upper (x : Effect d) (le : ∀ j, (x j).natAbs ≤ M) : edgeMagnitude x ≤ d*M := by
  have h := sum_map (List.ofFn fun j => (x j).natAbs) id (n := M) (by
    intro a m
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp m
    exact le i)
  simpa [edgeMagnitude] using h

private theorem neutral_repeats (H : Fin k → Effect d) (t : Nat) :
    wordEffect ((List.replicate t 0 : List (Fin (k+k+1))).map (offsetKind H)) = (fun _ => 0) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [List.replicate_succ,List.map_cons,wordEffect_cons,ih]
    funext j
    simp [offsetKind,addEffect]


namespace CycleBank
variable {E : Q → Q → Effect d → Prop} {o : Q} {H : Fin k → Effect d} {w : Effect d}
  (b : CycleBank E o H w)

def threshold (D : Nat) :=
  Small.price H * (d * (D + b.period * edgeMagnitude w)) * b.period

def cost (n : Nat) := Short.charge (List.finRange (k+k+1)) b.body n

theorem short_tail
    (latticeW : InEffectLattice H w) (delta : Effect d) (latticeD : InEffectLattice H delta)
    (size : edgeMagnitude delta ≤ D) (n : Nat) (hn : b.threshold D ≤ n)
    (x y : Vec d) (hx : ∀ j, b.buffer ≤ x j) (hy : ∀ j, b.buffer ≤ y j)
    (edgeEq : intVec y = addEffect (intVec x) (addEffect delta (scaleEffect n w))) :
    Short.Run E o o x y (b.cost n) := by
  let rn := b.period
  let r := n % rn
  let t := n/rn
  have lr : r ≤ rn := Nat.le_of_lt (Nat.mod_lt _ b.positive)
  obtain ⟨codes,eff,l⟩ := Small.short_codes (latticeD.add (latticeW.scale r))
  have mag : edgeMagnitude (addEffect delta (scaleEffect r w)) ≤
      d * (D + b.period * edgeMagnitude w) := by
    apply edge_upper
    intro j
    apply Nat.le_trans (Int.natAbs_add_le ..)
    apply Nat.add_le_add (Nat.le_trans (edge_abs_le delta j) size)
    rw [scaleEffect,Int.natAbs_mul,Int.natAbs_natCast]
    exact Nat.mul_le_mul lr (edge_abs_le ..)
  have len : codes.length ≤ t := Nat.le_trans l
    (Nat.le_trans (Nat.mul_le_mul_left _ mag) ((Nat.le_div_iff_mul_le b.positive).mpr hn))
  let req := codes ++ List.replicate (t-codes.length) 0
  have reqLen : req.length = t := by
    simp [req]
    omega
  have reqEffect : wordEffect (req.flatMap b.body) = addEffect delta (scaleEffect n w) := by
    rw [b.request_effect,reqLen]
    have off : wordEffect (req.map (offsetKind H)) = addEffect delta (scaleEffect r w) := by
      simp only [req,List.map_append,wordEffect_append,neutral_repeats]
      rw [eff]
      funext j
      simp [addEffect]
    rw [off]
    funext j
    have mul : t*b.period + r = n := by
      change (n/rn)*rn+n%rn = n
      rw [Nat.mul_comm (n/rn) rn]
      exact Nat.div_add_mod n rn
    have mEq := congrArg (fun a => scaleEffect a w j) mul
    simp only [scaleEffect,Int.natCast_add,Int.add_mul] at mEq
    simp only [scaleEffect,addEffect]
    omega

  have run := Short.uniform_run (List.finRange (k+k+1)) req b.body x y
    (List.nodup_finRange _) (fun a _ => List.mem_finRange a) (fun a _ => b.closed a)
    (by rw [reqEffect]; exact edgeEq) hx hy
  obtain ⟨u,h,g,v⟩ := run
  rw [reqLen] at h
  exact ⟨u,Nat.le_trans h (Nat.mul_le_mul_right _ (Nat.succ_le_succ
    (Nat.mul_le_mul_left _ (Nat.div_le_self n rn)))),g,v⟩
end CycleBank
end AckermannBVASS
