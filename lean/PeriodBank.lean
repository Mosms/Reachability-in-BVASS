import ShortSpine

namespace AckermannBVASS.Inventory
open Rows Dimension

def vectors (P : List (Vec d)) (i : Fin P.length) := intVec (P.get i)

theorem weighted (P : List (Vec d)) (c : Fin P.length → Nat) :
    weightedEffect (vectors P) (intVec c) = intVec (monoidSum P c) := by
  have aux (n : Nat) (f : Fin n → Nat) :
      (List.ofFn fun i => (f i : Int)).sum = ((List.ofFn f).sum : Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.ofFn_succ,List.sum_cons,Int.natCast_add]
      rw [ih (fun i => f i.succ)]
  funext j
  have h := aux _ (fun i : Fin P.length => c i * P.get i j)
  simp only [Int.natCast_mul] at h
  exact h

theorem weights (P : List (Vec d)) (c : Effect P.length) (h : ∀ i, 0 ≤ c i) :
    weightedEffect (vectors P) c = intVec (monoidSum P (fun i => (c i).toNat)) := by
  rw [← weighted]
  exact congrArg _ (funext fun i => (Int.toNat_of_nonneg (h i)).symm)

variable (T : Table D d q) (paths : Family.Paths D) (strong : Strong T) (o : Fin q)

def periods (t : {a // a ∈ tags T paths}) : Bank T o where
  size := t.val.colour.periods.length
  H := vectors t.val.colour.periods
  tour := by
    let E := Tail.edge T
    let r := t.val.row.edge
    let C := t.val.colour
    obtain ⟨l,hl⟩ := strong o r.source
    obtain ⟨s,hs⟩ := strong r.target o
    refine ⟨addEffect (wordEffect l)
      (addEffect (addEffect r.update (intVec C.base)) (wordEffect s)),?_⟩
    intro u v hu hv
    let a := monoidSum C.periods (fun i => (u i).toNat)
    let w := monoidSum C.periods (fun i => (v i).toNat)
    obtain ⟨N,tail⟩ := C.tail (add C.base a) w ⟨_,rfl⟩
      ⟨fun i => (v i).toNat,fun i => by
        change 0 < (v i).toNat
        apply Nat.pos_of_ne_zero
        intro e
        have l := Int.toNat_of_nonneg (Int.le_of_lt (hv i))
        rw [e] at l
        exact Int.ne_of_gt (hv i) l.symm,rfl⟩
    refine ⟨N,?_⟩
    intro k le
    have e := choice T paths t.property (tail k le)
    refine ⟨_,hl.append (.cons e hs),?_⟩
    rw [wordEffect_append,wordEffect_cons,weightedEffect_add,weightedEffect_scale,
      weights _ u hu,weights _ v (fun i => Int.le_of_lt (hv i))]
    funext j
    simp only [Tag.move,r,C,a,w,addEffect,intVec,add,nsmul,Int.natCast_add,Int.natCast_mul]
    omega

def loops : Bank T o where
  size := (baseGraph T paths).shortCycles.length
  H := (baseGraph T paths).generators
  tour := by
    apply finite_cycle_tour o strong
    intro c hc
    exact base_walk T paths (((baseGraph T paths).shortCycles_correct ..).mp hc).2

def data : Bank T o := (loops T paths strong o).join
  (merge (periods T paths strong o) (tags T paths).attach)

theorem pay (t : Tag D d q) (ht : t ∈ tags T paths)
    (f : Fin t.colour.periods.length → Nat) :
    Hull (data T paths strong o).H (intVec (monoidSum t.colour.periods f)) := by
  apply Hull.right
  apply merged (periods T paths strong o) (List.mem_attach _ ⟨t,ht⟩)
  exact ⟨intVec f,fun _ => Int.natCast_nonneg _,weighted _ _⟩

end AckermannBVASS.Inventory
