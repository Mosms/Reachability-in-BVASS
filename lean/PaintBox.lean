import PaintValue

namespace AckermannBVASS.Paint
open Eliminate Rank

def box (q n B : Nat) := (List.finRange q).flatMap fun p =>
  (boxVectors (2*B+2) n).map fun z => (p,z)

def key (q n B : Nat) (i : Fin (box q n B).length) := ((box q n B).get i).1

def tag (B : Nat) (x : Int) := if x.natAbs ≤ B then (x+B).toNat else 2*B+2

theorem recover (e : tag B x = tag B y) (le : x.natAbs ≤ B) : x = y := by
  unfold tag at e
  split at e <;> split at e <;> omega

variable (L : List (Effect d)) (B : Nat)

def stamp (x : Vec d) : Vec L.length := fun i => tag B (dot (L.get i) (intVec x))

theorem table (q : Nat) :
    ∃ code : Fin q → Vec d → Fin (box q L.length B).length,
    (∀ p x, key q L.length B (code p x) = p) ∧
    ∀ g ∈ L, ∀ i x y, code i x = code i y → (dot g (intVec x)).natAbs ≤ B →
      dot g (intVec x) = dot g (intVec y) := by
  have found (p : Fin q) (x : Vec d) : ∃ i, (box q L.length B).get i = (p,stamp L B x) := by
    apply List.mem_iff_get.mp
    refine List.mem_flatMap.mpr ⟨p,List.mem_finRange _,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
    apply (boxVectors_correct ..).mpr
    intro i
    unfold stamp tag
    split <;> omega
  let code := fun p x => Classical.choose (found p x)
  have eq (p x) : (box q L.length B).get (code p x) = (p,stamp L B x) :=
    Classical.choose_spec (found p x)
  refine ⟨code,fun p x => congrArg Prod.fst (eq p x),?_⟩
  intro g mem p x y same small
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp mem
  have e := eq p x
  rw [same,eq] at e
  exact recover (congrFun (congrArg Prod.snd e.symm) i) small

def bound (q W : Nat) := cutoff d (box q L.length B).length W (norm (zero d))

theorem bounded {S : System (Fin q) d} (bin : Binary S)
    (pos : 1 ≤ W) (loss : maxNegative (S := S) W)
    (t : Tree d (Fin q)) (ht : t.Valid S) :
    ∃ u, t.Pruning u ∧ u.Valid S ∧ u.height ≤ bound L B q W ∧
    ∀ g ∈ L, Below g B u → dot g (intVec t.root.2) = dot g (intVec u.root.2) := by
  obtain ⟨code,back,dist⟩ := table L B q
  let f := key q L.length B
  obtain ⟨a,eq,va,pa⟩ := paint f S code back bin t ht
  obtain ⟨b,pr,vb,_,le⟩ := pruning_bound d _ _ W pos (negative f S loss) a (zero d) va
    (fun _ => Nat.zero_le _)
  subst t
  refine ⟨erase f b,prune f pr, (valid f S _ vb),Nat.le_trans (height f b) le,?_⟩
  intro g mem lo
  have low : Below g B b := by
    intro u h
    simpa only [root] using lo (erase f u) (subtree f h)
  simpa only [root] using value (dist g mem) pr pa va vb low

end AckermannBVASS.Paint
