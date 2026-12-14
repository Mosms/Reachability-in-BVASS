import Modular

namespace AckermannBVASS.Modular
open Rows Rank Siblings
open Eliminate (dot dot_add swap dot_zero)

variable (M : Nat) (s : Fin m → Fin q) (v : Fin m → Int) (h : Effect d) (T : Table D d q)
local notation "U" => table M s v h T

theorem pair (p l r : Fin m) (a : Effect d) :
    (rule (system U) [p,l] r a ∨ rule (system U) [l,p] r a) ↔
    (rule (system T) [s p,s l] (s r) a ∨ rule (system T) [s l,s p] (s r) a) ∧
    (v p + v l + dot h a) % M = v r % M := by
  simp only [rule_spec,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Int.add_zero,Int.add_comm (v l) (v p)]
  simp [or_and_right]

theorem eval_add (a b : Effect d) :
    dot h (addEffect a b) = dot h a + dot h b := by
  rw [swap h,dot_add,swap a,swap b]

theorem back (run : Reach (system U) p x) :
    Reach (system T) (s p) x ∧ dot h (intVec x) % M = v p % M := by
  obtain ⟨k,t⟩ := bounded_rank (binary M s v h T) (fun _ _ => False) run
  clear run
  suffices AtMost (roots T) k (s p) x ∧ dot h (intVec x) % M = v p % M from
    ⟨Rank.sound (fun _ _ h => h.elim) this.1,this.2⟩
  induction t with
  | start e =>
    rcases e with no | ⟨a,h,eq⟩
    · contradiction
    obtain ⟨_,ha,tag⟩ := (rule_spec ..).mp h
    exact ⟨.start (.inr ⟨a,ha,eq⟩),by rw [show intVec _ = a from funext eq]; simpa [total] using tag⟩
  | up _ ih => exact ⟨.up ih.1,ih.2⟩
  | @one p r a k x z e _ eq ih =>
    obtain ⟨_,ha,tag⟩ := (rule_spec ..).mp e
    refine ⟨.one ha ih.1 eq,?_⟩
    rw [show intVec z = addEffect (intVec x) a from funext eq,eval_add,Int.add_emod,ih.2,Int.emod_add_emod,Int.add_emod_emod]
    simpa [total] using tag
  | @two p l r a k x y z e _ _ eq left right =>
    obtain ⟨ha,tag⟩ := (pair M s v h T ..).mp e
    refine ⟨.two ha left.1 right.1 eq,?_⟩
    rw [show intVec z = addEffect (addEffect (intVec x) (intVec y)) a from funext eq,
      eval_add,eval_add,Int.add_emod,Int.add_emod (dot h (intVec x)),left.2,right.2,
        Int.emod_add_emod (v p),Int.add_emod_emod (v p),Int.emod_add_emod,Int.add_emod_emod,tag]


variable (i : Fin d)
def index (q M : Nat) := (List.finRange q).flatMap fun p =>
  (List.finRange M).map (Prod.mk p)


variable (p₀ : Fin q) (pos : 0 < M)
def read (p : Fin q) (h : 0 < M) :=
  Arity.readState (index q M) (p,⟨0,h⟩)
def code (p : Fin q) (x : Vec d) (h : 0 < M) :=
  Arity.number (index q M) (p,⟨x i % M,Nat.mod_lt _ h⟩)

theorem read_code (p : Fin q) (x : Vec d) :
    read M p₀ pos (code M i p x pos) = (p,⟨x i % M,Nat.mod_lt _ pos⟩) :=
  Arity.read_num _ (List.mem_flatMap.mpr ⟨p,List.mem_finRange _,
    List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩)
def tagged (p : Fin q) (h : 0 < M) :=
  table M (fun j => (read M p h j).1) (fun j => ((read M p h j).2.val : Int)) (unitCoeff i 1) T
end AckermannBVASS.Modular
