import FixedReturn
import AffineLift
import ReverseWeight
namespace AckermannBVASS.Siblings
open Rows Tail Inventory

variable {solve : Unary.Solver D d} {sel : Fin n → Fin d} {T U : Table D d q}
  {M L : List (Mark q n)} {b : Vec n} {C : List (Mark q d)}

def reverseLimit (q B : Nat) (b : Vec n) := cutoff n q (1+B) (norm b)

theorem reverse_limit (l : mass solve sel T M ≤ B) :
    UnaryPrune.bound (graph solve sel T M) b ≤ reverseLimit q B b := by
  unfold UnaryPrune.bound reverseLimit cutoff
  have w : UnaryPrune.W (graph solve sel T M) ≤ 1+B := Nat.add_le_add_left l _
  change (max 2 (max q (max (norm b) _))) ^ _ ≤ _
  exact Nat.pow_le_pow_left (by omega) _

structure LiftData (sel : Fin n → Fin d) (U : Table D d q) (b : Vec n) (z : Mark q n)
    (h : Nat) where
  count : Nat
  H : Fin count → Effect d
  w : Vec d
  a : Effect d
  y : Vec d
  m : Nat
  bank : CycleBank (short U h) z.1 H (intVec w)
  data : Data sel U b z.1 H w
  charge : coset U z.1 H a
  eq : Tail.mask sel a = intVec z.2
  run : Height.small (system U) h z.1 y
  high : ∀ j, bank.buffer ≤ y j
  routes : Routes sel U b z.1 h m

def LiftData.factor {z : Mark q n} (g : LiftData sel U b z h) (R B : Nat) :=
  liftFactor g.bank g.a g.y (returnFactor g.bank.buffer g.m (reverseLimit q B b) d R)

theorem step_affine (tags : tableBound solve T R)
    (data : ∀ z ∈ L, ∃ g : LiftData sel (withLeaves T C) b z h, g.factor R B ≤ a) :
    AffineStep solve sel T (withLeaves T C) b L a B h := by
  intro M s massBound le valid z m act
  obtain ⟨g,f⟩ := data z m
  obtain ⟨r,x,u,dom,t,l,w,tr⟩ := success_short tags valid (Bool.and_eq_true .. |>.mp act).2
  have k := reverse_limit (b := b) massBound
  obtain ⟨y,v,high,path,trace,len,mag⟩ := close_small g.routes le t tr dom
    (Nat.le_trans l k) (Nat.le_trans w (Nat.mul_le_mul_right _ k)) g.bank.buffer
  obtain ⟨v,run,bnd,eq⟩ := affine_lift g.data g.charge g.eq (higher g.bank le)
    (small_up g.run le) g.high path trace high (Nat.le_succ s) mag len
  have p := Nat.mul_le_mul_right (s+1) f
  exact ⟨v,small_up run p,Nat.le_trans bnd p,eq⟩

theorem activation_height (tags : tableBound solve T R)
    (massBound : mass solve sel T (L++restrictList sel C) ≤ B)
    (data : ∀ z ∈ L, ∃ g : LiftData sel (withLeaves T C) b z h, g.factor R B ≤ a)
    (le : h ≤ s) (pos : 1 ≤ s) (init : ∀ u ∈ C, norm u.2 ≤ s) (k : Nat) :
    BoundedLifts sel (withLeaves T C) (loop solve sel T b k L (restrictList sel C))
      ((a+1)^k*(s+1)-1) :=
  loop_bounded (step_affine tags data) massBound le (cache_bounded T pos init) k
end AckermannBVASS.Siblings
