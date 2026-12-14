import SideCost

namespace AckermannBVASS.Restrict
open Rows Trees Relations Siblings Rank
open Eliminate (dot Separator)

def ceiling (h : Effect d) (L : Nat) :=
  (dot h (fun i => if 0 < h i then (L : Int) else 0)).natAbs

theorem upper {H : Fin m → Effect d} (sep : Separator sel H h)
    (le : inside sel L x) : dot h (intVec x) ≤ (ceiling h L : Int) := by
  let y : Effect d := fun i => if 0 < h i then (L : Int) else 0
  have pos (i : Fin d) : 0 ≤ h i * (y i + (-1)*intVec x i) := by
    by_cases p : 0 < h i
    · have seen : Directions.seen sel i = true := by
        cases e : Directions.seen sel i with
        | false => have := sep.sign i e; omega
        | true => rfl
      obtain ⟨j,rfl⟩ := (Directions.seen_spec ..).mp seen
      have := le j
      apply Int.mul_nonneg (Int.le_of_lt p)
      simp only [y,p,ite_true,intVec,Int.neg_mul,Int.one_mul]
      omega
    · have a : h i ≤ 0 := by omega
      simp only [y,p,ite_false,intVec,Int.zero_add,Int.neg_mul,Int.one_mul,Int.mul_neg]
      have := Int.mul_nonpos_of_nonpos_of_nonneg a (Int.natCast_nonneg (x i))
      omega
  have ok := Eliminate.nonneg h (addEffect y (fun i => (-1) * intVec x i)) pos
  rw [eval_add,Eliminate.swap h (fun i => (-1) * intVec x i),Eliminate.dot_mul,
    Eliminate.swap (intVec x),Int.neg_mul,Int.one_mul] at ok
  change _ ≤ ((dot h y).natAbs : Int)
  omega

def tags (q B : Nat) : List (Fin q × Int) := (List.finRange q).flatMap fun p =>
  (List.range (2*B+1)).map fun (i : Nat) => (p,(i : Int)-B)

def key (q B : Nat) := (tags q B).get
def state (q B : Nat) := fun i => (key q B i).1
def value (q B : Nat) := fun i => (key q B i).2

theorem tag_exists (p : Fin q) (z : Int) (bound : z.natAbs ≤ B) :
    ∃ i, state q B i = p ∧ value q B i = z := by
  have h : (p,z) ∈ tags q B :=
    List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr
      ⟨(z+B).toNat,List.mem_range.mpr (by omega),Prod.ext rfl (by dsimp; omega)⟩⟩
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp h
  exact ⟨i,congrArg Prod.fst hi,congrArg Prod.snd hi⟩

variable {T : Table D d q} (routes : Routes T) (solve : Unary.Solver D d) (h : Effect d) (U : Nat)

def rangeBound := prices T h solve + 2*fare routes h + U

theorem available (ok : Conservative T h) (side : SideLeaves T) (bin : Binary (system T)) :
    let B := rangeBound routes solve h U
    Available T h U (state q B) (value q B) := by
  dsimp only
  rintro p x hx ⟨r,w,path,le⟩
  have := lower routes solve ok side bin hx
  have := cheap routes h ok path
  apply tag_exists
  unfold rangeBound
  omega

def restrictTable (T : Table D d q) (h : Effect d) (B : Nat) :=
  table (state q B) (value q B) h T

def merge (B : Nat) (F : Sets D d (tags q B).length) (p : Fin q) :=
  Form.union ((List.finRange (tags q B).length).filter fun i => state q B i == p) F

theorem merge_spec (ok : Conservative T h) (side : SideLeaves T) (bin : Binary (system T))
    (A : Reindex.Full (restrictTable T h (rangeBound routes solve h U))) (p : Fin q) (x : Vec d)
    (le : dot h (intVec x) ≤ (U : Int)) :
    (merge (rangeBound routes solve h U) A.form p).atVec x ↔ Reach (system T) p x := by
  simp only [merge,Form.union_spec,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,A.spec]
  constructor
  · rintro ⟨i,rfl,run⟩
    exact (back _ _ h T run).1
  · intro run
    obtain ⟨k,t⟩ := bounded_rank bin (fun _ _ => False) run
    obtain ⟨i,hi,_,r⟩ := forward (available routes solve h U ok side bin) t (top T h U le)
    exact ⟨i,hi,Rank.sound (fun _ _ h => h.elim) r⟩

end AckermannBVASS.Restrict
