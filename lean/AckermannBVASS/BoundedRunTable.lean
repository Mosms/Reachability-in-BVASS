import AckermannBVASS.FiniteSpineBasis
import AckermannBVASS.OrdinaryCycles

namespace AckermannBVASS

def wordsOfLength (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (wordsOfLength alphabet n).map (a :: ·)

theorem wordsOfLength_correct (alphabet : List α) (n : Nat) (xs : List α) :
    xs ∈ wordsOfLength alphabet n ↔ xs.length = n ∧ ∀ x ∈ xs, x ∈ alphabet := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [wordsOfLength]
  | succ n ih =>
    cases xs with
    | nil => simp [wordsOfLength]
    | cons x xs =>
      simp only [wordsOfLength,List.mem_flatMap,List.mem_map,List.cons.injEq,List.length_cons,
        Nat.succ.injEq]
      constructor
      · rintro ⟨a,ha,ys,hy,rfl,rfl⟩
        have ⟨len,all⟩ := (ih _).mp hy
        exact ⟨len,fun b hb => (List.mem_cons.mp hb).elim (fun e => e.symm ▸ ha) (all b)⟩
      · rintro ⟨len,all⟩
        exact ⟨x,all x (by simp),xs,(ih _).mpr ⟨len,fun b hb => all b (by simp [hb])⟩,rfl,rfl⟩

theorem Tree.height_pos (t : Tree d Q) : 0 < t.height := by
  cases t
  rw [height]
  omega

theorem Tree.height_node_le {τ : Transition Q d} {x z : Vec d} {ts : List (Tree d Q)} {H : Nat} :
    (Tree.node τ z x ts).height ≤ H+1 ↔ ∀ t ∈ ts, t.height ≤ H := by
  rw [Tree.height,RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _),List.attach_map_val]
  constructor
  · intro h t ht
    have max := RecordTree.le_maximum ((List.mem_map (f := Tree.height)).mpr ⟨t,ht,rfl⟩)
    omega
  · intro h
    have max : RecordTree.maximum (ts.map Tree.height) ≤ H := by
      apply RecordTree.maximum_le
      intro a ha
      obtain ⟨t,mem,rfl⟩ := List.mem_map.mp ha
      exact h t mem
    omega

namespace PlainSystem

def vectorEq (x y : Vec d) : Bool := (List.finRange d).all fun j => x j == y j

theorem vectorEq_iff (x y : Vec d) : vectorEq x y = true ↔ x = y := by
  constructor
  · intro h
    funext j
    exact beq_iff_eq.mp (List.all_eq_true.mp h j (List.mem_finRange _))
  · rintro rfl
    simp [vectorEq]

def rootEq (t u : Tree d (Fin q)) : Bool :=
  t.root.1 == u.root.1 && vectorEq t.root.2 u.root.2

theorem rootEq_iff (t u : Tree d (Fin q)) : rootEq t u = true ↔ t.root = u.root := by
  simp [rootEq,vectorEq_iff,Prod.ext_iff]

def representatives : List (Tree d (Fin q)) → List (Tree d (Fin q))
  | [] => []
  | t::ts =>
    if ts.any (rootEq t) then representatives ts else t :: representatives ts

theorem representatives_subset (ts : List (Tree d (Fin q))) : representatives ts ⊆ ts := by
  induction ts with
  | nil => exact fun _ h => h
  | cons t ts ih =>
    intro u hu
    unfold representatives at hu
    split at hu
    · exact List.mem_cons_of_mem _ (ih hu)
    · rcases List.mem_cons.mp hu with rfl | tail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih tail)

theorem representatives_complete {t : Tree d (Fin q)} (ts : List (Tree d (Fin q))) (ht : t ∈ ts) :
    ∃ u ∈ representatives ts, t.root = u.root := by
  induction ts generalizing t with
  | nil => cases ht
  | cons v vs ih =>
    unfold representatives
    by_cases has : vs.any (rootEq v) = true
    · simp only [has,ite_true]
      rcases List.mem_cons.mp ht with rfl | tail
      · obtain ⟨w,hw,eq⟩ := List.any_eq_true.mp has
        obtain ⟨u,hu,eq'⟩ := ih hw
        exact ⟨u,hu,((rootEq_iff _ _).mp eq).trans eq'⟩
      · exact ih tail
    · simp only [has]
      rcases List.mem_cons.mp ht with rfl | tail
      · exact ⟨t,List.mem_cons_self,rfl⟩
      · obtain ⟨u,hu,eq⟩ := ih tail
        exact ⟨u,List.mem_cons_of_mem _ hu,eq⟩

theorem representatives_keys_nodup (ts : List (Tree d (Fin q))) :
    ((representatives ts).map Tree.root).Nodup := by
  induction ts with
  | nil => simp [representatives]
  | cons t ts ih =>
    unfold representatives
    split
    · exact ih
    · rename_i absent
      refine List.nodup_cons.mpr ⟨?_,ih⟩
      intro duplicate
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp duplicate
      exact absent (List.any_eq_true.mpr ⟨w,representatives_subset ts hw,(rootEq_iff _ _).mpr eq.symm⟩)

def buildNode (τ : Transition (Fin q) d) (ts : List (Tree d (Fin q))) : Option (Tree d (Fin q)) :=
  let raw : Effect d := fun j => τ.update j + (sumList (ts.map (fun t => t.root.2)) j : Int)
  if ts.map (fun t => t.root.1) == τ.children && (List.finRange d).all (fun j => decide (0 ≤ raw j)) then
    some (.node τ (zero d) (fun j => (raw j).toNat) ts)
  else none

private theorem zero_label (S : PlainSystem Q d) {τ : Transition Q d} {z : Vec d} :
    (∃ X, (τ,X) ∈ S.labelled.rules ∧ X z) ↔ τ ∈ S.rules ∧ z = zero d := by
  constructor
  · rintro ⟨X,mem,h⟩
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨ht,h⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨τ,h,rfl⟩,rfl⟩

theorem buildNode_valid {S : PlainSystem (Fin q) d} {τ : Transition (Fin q) d}
    (rule : τ ∈ S.rules) {ts : List (Tree d (Fin q))}
    (children : ∀ t ∈ ts, t.Valid S.labelled) {u : Tree d (Fin q)}
    (built : buildNode τ ts = some u) : u.Valid S.labelled := by
  simp only [buildNode] at built
  split at built
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    obtain ⟨states,guards⟩ := ok
    have eq := Option.some.inj built
    rw [← eq]
    apply Tree.valid_node ((zero_label S).mpr ⟨rule,rfl⟩) (beq_iff_eq.mp states) _ children
    intro j
    have h := of_decide_eq_true (List.all_eq_true.mp guards j (List.mem_finRange _))
    simpa [zero] using Int.toNat_of_nonneg h
  · simp at built

theorem buildNode_height {τ : Transition (Fin q) d} {ts : List (Tree d (Fin q))}
    {u : Tree d (Fin q)} {H : Nat} (built : buildNode τ ts = some u)
    (children : ∀ t ∈ ts, t.height ≤ H) : u.height ≤ H+1 := by
  simp only [buildNode] at built
  split at built
  · rw [← Option.some.inj built]
    exact Tree.height_node_le.mpr children
  · simp at built

private theorem same_roots {τ : Transition (Fin q) d} {z x : Vec d}
    {ts us : List (Tree d (Fin q))} (sz : z = zero d)
    (states : ts.map (fun t => t.root.1) = τ.children)
    (eq : equation τ.update z (ts.map (fun t => t.root.2)) x)
    (childEq : us.map Tree.root = ts.map Tree.root) :
    buildNode τ us = some (.node τ (zero d) x us) := by
  have es := congrArg (List.map Prod.fst) childEq
  have ev := congrArg (List.map Prod.snd) childEq
  simp only [List.map_map,Function.comp_def] at es ev
  have chosen : ∀ j, τ.update j + (sumList (us.map (fun t => t.root.2)) j : Int) = (x j : Int) := by
    intro j
    simpa [ev,sz,zero] using (eq j).symm
  unfold buildNode
  simp [es,states,chosen]

def runTable (S : PlainSystem (Fin q) d) : Nat → List (Tree d (Fin q))
  | 0 => []
  | H+1 =>
    let lower := S.runTable H
    representatives (S.rules.flatMap fun τ =>
      (wordsOfLength lower τ.children.length).filterMap (buildNode τ))

theorem runTable_sound (S : PlainSystem (Fin q) d) (H : Nat) {t : Tree d (Fin q)}
    (mem : t ∈ S.runTable H) : t.Valid S.labelled ∧ t.height ≤ H := by
  induction H generalizing t with
  | zero => simp [runTable] at mem
  | succ H ih =>
    unfold runTable at mem
    obtain ⟨τ,rule,ht⟩ := List.mem_flatMap.mp (representatives_subset _ mem)
    obtain ⟨ts,inWords,built⟩ := List.mem_filterMap.mp ht
    have each := (wordsOfLength_correct _ _ _).mp inWords |>.2
    exact ⟨buildNode_valid rule (fun c hc => (ih (each c hc)).1) built,
      buildNode_height built (fun c hc => (ih (each c hc)).2)⟩

theorem choose_roots (ts as : List (Tree d (Fin q)))
    (h : ∀ t ∈ ts, ∃ u ∈ as, t.root = u.root) :
    ∃ us : List (Tree d (Fin q)), us.map Tree.root = ts.map Tree.root ∧
      us.length = ts.length ∧ ∀ u ∈ us, u ∈ as := by
  induction ts with
  | nil => exact ⟨[],rfl,rfl,by simp⟩
  | cons t ts ih =>
    obtain ⟨u,hu,root⟩ := h t (by simp)
    obtain ⟨us,roots,len,each⟩ := ih (fun v hv => h v (by simp [hv]))
    exact ⟨u::us,by simp [root,roots],by simp [len],fun r hr =>
      (List.mem_cons.mp hr).elim (fun eq => eq.symm ▸ hu) (each r)⟩

theorem runTable_complete (S : PlainSystem (Fin q) d) (H : Nat) {t : Tree d (Fin q)}
    (valid : t.Valid S.labelled) (height : t.height ≤ H) :
    ∃ u ∈ S.runTable H, t.root = u.root := by
  induction H generalizing t with
  | zero => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le t.height_pos height))
  | succ H ih =>
    cases t with
    | node τ z x ts =>
      have small := Tree.height_node_le.mp height
      rw [Tree.Valid] at valid
      obtain ⟨rule,sz⟩ := (zero_label S).mp valid.1
      obtain ⟨us,roots,len,each⟩ := choose_roots ts (S.runTable H)
        (fun c hc => ih (valid.2.2.2 c hc) (small c hc))
      have arity := congrArg List.length valid.2.1
      rw [List.length_map] at arity
      have words := (wordsOfLength_correct _ _ _).mpr ⟨len.trans arity,each⟩
      have build := same_roots sz valid.2.1 valid.2.2.1 roots
      unfold runTable
      have candidate : (Tree.node τ (zero d) x us) ∈ S.rules.flatMap (fun r =>
          (wordsOfLength (S.runTable H) r.children.length).filterMap (buildNode r)) :=
        List.mem_flatMap.mpr ⟨τ,rule,List.mem_filterMap.mpr ⟨us,words,build⟩⟩
      obtain ⟨u,hu,root⟩ := representatives_complete _ candidate
      exact ⟨u,hu,root⟩

theorem runTable_keys_nodup (S : PlainSystem (Fin q) d) (H : Nat) :
    ((S.runTable H).map Tree.root).Nodup := by
  cases H with
  | zero => simp [runTable]
  | succ => exact representatives_keys_nodup _

end PlainSystem
end AckermannBVASS
