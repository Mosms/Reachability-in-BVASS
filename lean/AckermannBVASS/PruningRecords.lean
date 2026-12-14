import AckermannBVASS.PruningAnnotations

namespace AckermannBVASS

private theorem length_flatMap_uniform {l : List α} {f : α → List β} {n : Nat}
    (h : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp [List.flatMap_cons,List.length_append,h a (by simp),ih (fun b hb => h b (by simp [hb])),
      Nat.add_mul,Nat.add_comm]

namespace MarkMask

def assignments (K : MarkMask d) : List Nat → List (List (Fin d × Nat))
  | [] => [[]]
  | n :: ns =>
    K.remaining.flatMap fun i =>
      (List.range n).flatMap fun v => (K.assignments ns).map ((i,v) :: ·)

theorem assignments_length (K : MarkMask d) (ns : List Nat) :
    (K.assignments ns).length = K.level^ns.length * ns.prod := by
  induction ns with
  | nil => simp [assignments]
  | cons n ns ih =>
    rw [assignments,length_flatMap_uniform
      (n := n*(K.level^ns.length*ns.prod))]
    · simp only [List.length_cons,List.prod_cons,Nat.pow_succ,level]
      ac_rfl
    · intro i _
      rw [length_flatMap_uniform (n := K.level^ns.length*ns.prod)]
      · simp
      · intro v _
        simpa using ih

theorem map_mem_assignments (K : MarkMask d) (x : Vec d)
    (cs : List (Fin d)) (caps : List Nat) (len : cs.length = caps.length)
    (coordinates : ∀ j ∈ cs, K j = false)
    (values : ∀ i (hi : i < cs.length), x cs[i] < caps[i]'(len ▸ hi)) :
    cs.map (fun j => (j,x j)) ∈ K.assignments caps := by
  induction caps generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [assignments]
    | cons => simp at len
  | cons n ns ih =>
    cases cs with
    | nil => simp at len
    | cons c cs =>
      rw [List.map_cons,assignments,List.mem_flatMap]
      refine ⟨c,(mem_remaining _).mpr (coordinates _ (by simp)),List.mem_flatMap.mpr ?_⟩
      have first := values 0 (by simp)
      simp only [List.getElem_cons_zero] at first
      refine ⟨x c,List.mem_range.mpr first,List.mem_map.mpr ⟨_,?_,rfl⟩⟩
      exact ih cs (by simpa using len) (fun j hj => coordinates j (by simp [hj]))
        (fun i hi => by
          have bound := values (i+1) (by simpa using hi)
          exact bound)

def readAssignment (xs : List (Fin d × Nat)) (j : Fin d) : Nat :=
  match xs with
  | [] => 0
  | (i,v) :: xs => if i = j then v else readAssignment xs j

theorem read_map_eq (cs : List (Fin d)) (x : Vec d) (j : Fin d) :
    readAssignment (cs.map (fun i => (i,x i))) j = if j ∈ cs then x j else 0 := by
  induction cs with
  | nil => simp [readAssignment]
  | cons c cs ih =>
    by_cases e : c = j
    · subst c
      simp [readAssignment]
    · simp [readAssignment,e,Ne.symm e,ih]

end MarkMask

namespace PruneLabel

def keysAt (B : PruneBounds) (K : MarkMask d) (q : Nat) : List (PruneKey d q) :=
  (List.finRange q).flatMap fun p =>
    (K.assignments (B.caps K.level)).map fun c => (p,K,MarkMask.readAssignment c)

theorem keysAt_length (B : PruneBounds) (K : MarkMask d) (q : Nat) :
    (keysAt B K q).length = q * K.level^K.level * (B.caps K.level).prod := by
  unfold keysAt
  rw [length_flatMap_uniform (n := K.level^K.level * (B.caps K.level).prod)]
  · simp [Nat.mul_assoc]
  · intro p _
    rw [List.length_map,MarkMask.assignments_length,B.caps_length]

theorem Bounded.mem_keysAt {B : PruneBounds} {a : PruneLabel d q} (h : Bounded B a) :
    a.key ∈ keysAt B a.marked q := by
  obtain ⟨cs,len,mem,values⟩ := h
  unfold keysAt
  refine List.mem_flatMap.mpr ⟨a.rule.target,by simp,List.mem_map.mpr ?_⟩
  refine ⟨cs.map (fun j => (j,a.value j)),?_,?_⟩
  · apply MarkMask.map_mem_assignments _ _ _ _ (len.trans (B.caps_length _).symm)
      (fun j hj => (mem j).mp hj)
    intro i hi
    rw [B.caps_get,← len]
    exact values i hi
  · change (a.rule.target,a.marked,MarkMask.readAssignment _) =
      (a.rule.target,a.marked,fun j => if a.marked j then 0 else a.value j)
    congr 2
    funext j
    rw [MarkMask.read_map_eq]
    cases h : a.marked j <;> simp [h,mem]

end PruneLabel

namespace RecordTree

theorem Chain.pairwise {r : α → α → Prop} {l : List α}
    (h : Chain r l) (trans : ∀ a b c, r a b → r b c → r a c) : l.Pairwise r := by
  induction h with
  | nil => exact .nil
  | singleton => simp
  | @cons a b l ab _ ih =>
    refine .cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | mem
    · exact ab
    · exact trans a b c ab ((List.pairwise_cons.mp ih).1 c mem)

theorem pairwise_comparable {r : α → α → Prop} {l : List α} (h : l.Pairwise r)
    {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ r a b ∨ r b a := by
  induction h with
  | nil => simp at ha
  | @cons x l rel _ ih =>
    rcases List.mem_cons.mp ha with eqA | insideA
    · rcases List.mem_cons.mp hb with eqB | insideB
      · exact .inl (eqA.trans eqB.symm)
      · exact .inr (.inl (eqA ▸ rel b insideB))
    · rcases List.mem_cons.mp hb with eqB | insideB
      · exact .inr (.inr (eqB ▸ rel a insideA))
      · exact ih insideA insideB

theorem Branch.all_good {localRule : α → List α → Prop} {t : RecordTree α} {l : List α}
    (br : Branch t l) (h : Good localRule t) {a : α} (mem : a ∈ l) :
    ∃ cs, localRule a cs := by
  obtain ⟨u,down,eq⟩ := br.subtree_of_mem mem
  have h := h.subtree down
  cases u with
  | node b ds =>
    rw [Good] at h
    change b = a at eq
    exact ⟨ds.map label,eq ▸ h.1⟩

end RecordTree

end AckermannBVASS
