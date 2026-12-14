import AckermannBVASS.CycleDecomposition
import AckermannBVASS.PruningBound

namespace AckermannBVASS

/-- A spine edge all of whose side witnesses satisfy a specified predicate. -/
def RestrictedSpine (S : System Q d) (allow : Tree d Q → Prop)
    (p q : Q) (e : Effect d) : Prop :=
  ∃ τ : Transition Q d, ∃ X z, ∃ before after : List (Tree d Q),
    (τ,X) ∈ S.rules ∧ X z ∧ τ.target = q ∧
      τ.children = before.map (fun t => t.root.1) ++ p :: after.map (fun t => t.root.1) ∧
    (∀ t ∈ before ++ after, t.Valid S ∧ allow t) ∧ e = spineEffect τ z (before ++ after)

theorem RestrictedSpine.mono {S : System Q d} {a b : Tree d Q → Prop} {e : Effect d}
    (inc : ∀ t, a t → b t) (h : RestrictedSpine S a p q e) : RestrictedSpine S b p q e := by
  obtain ⟨τ,X,z,L,R,rule,lab,target,states,sides,eq⟩ := h
  refine ⟨τ,X,z,L,R,rule,lab,target,states,?_,eq⟩
  intro t mem
  exact ⟨(sides t mem).1,inc t (sides t mem).2⟩

theorem RestrictedSpine.forget {S : System Q d} {a : Tree d Q → Prop} {e : Effect d}
    (h : RestrictedSpine S a p q e) : SpineEdge S p q e := by
  obtain ⟨τ,X,z,L,R,rule,lab,target,states,sides,eq⟩ := h
  exact ⟨τ,X,z,L,R,rule,lab,target,states,fun t ht => (sides t ht).1,eq⟩

theorem SpineEdge.restrict_true {S : System Q d} {e : Effect d}
    (h : SpineEdge S p q e) : RestrictedSpine S (fun _ => True) p q e := by
  obtain ⟨τ,X,z,L,R,rule,lab,target,states,sides,eq⟩ := h
  exact ⟨τ,X,z,L,R,rule,lab,target,states,fun t ht => ⟨sides t ht,trivial⟩,eq⟩

theorem EffectWalk.mono {E F : Q → Q → Effect d → Prop}
    (h : EffectWalk E p q w) (inc : ∀ p q e, E p q e → F p q e) :
    EffectWalk F p q w := by
  induction h with
  | nil => exact .nil
  | cons edge _ ih => exact .cons (inc _ _ _ edge) ih

noncomputable def Tree.weight (t : Tree d Q) : Nat := sizeOf t

theorem Tree.child_size_lt {t : Tree d Q} {τ : Transition Q d} {z x : Vec d}
    {cs : List (Tree d Q)} (h : t ∈ cs) : t.weight < (Tree.node τ z x cs).weight := by
  have h := List.sizeOf_lt_of_mem h
  simp only [Tree.weight,Tree.node.sizeOf_spec]
  omega

theorem Tree.Subtree.size_le {u t : Tree d Q} (h : u.Subtree t) :
    u.weight ≤ t.weight := by
  induction h with
  | self => exact Nat.le_refl _
  | descend mem _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Tree.child_size_lt mem))

theorem Tree.Subtree.valid {S : System Q d} {u t : Tree d Q} (h : u.Subtree t)
    (valid : t.Valid S) : u.Valid S := by
  induction h with
  | self => exact valid
  | descend mem _ ih => exact ih (Tree.valid_child valid mem)

theorem Tree.Subtree.restricted_spine {S : System Q d} {u t : Tree d Q} (h : u.Subtree t)
    (valid : t.Valid S) :
    ∃ w, EffectWalk (RestrictedSpine S (fun v => v.weight < t.weight)) u.root.1 t.root.1 w ∧
      wordEffect w = difference t.root.2 u.root.2 := by
  induction h with
  | self =>
    exact ⟨[],.nil,by funext j; simp [wordEffect,difference]⟩
  | @descend v ts τ z x mem _ ih =>
    obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp mem
    obtain ⟨w,walk,effect⟩ := ih (Tree.valid_child valid mem)
    let a := spineEffect τ z (L++R)
    have sv : v.weight < (Tree.node τ z x (L ++ v :: R)).weight := Tree.child_size_lt mem
    have pref := walk.mono (F := RestrictedSpine S (fun w => w.weight < (Tree.node τ z x (L++v::R)).weight))
      (fun _ _ _ e => e.mono (fun _ h => Nat.lt_trans h sv))
    rw [Tree.Valid] at valid
    obtain ⟨⟨X,rule,lab⟩,states,values,children⟩ := valid
    have edge : RestrictedSpine S (fun w => w.weight < (Tree.node τ z x (L++v::R)).weight)
        v.root.1 τ.target a := by
      refine ⟨τ,X,z,L,R,rule,lab,rfl,by simpa using states.symm,?_,rfl⟩
      intro w hw
      have h : w ∈ L++v::R := by
        rcases List.mem_append.mp hw with left | right
        · exact List.mem_append_left _ left
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
      exact ⟨children w h,Tree.child_size_lt h⟩
    refine ⟨w++[a],pref.append (.cons edge .nil),?_⟩
    rw [wordEffect_append,effect]
    funext j
    have eq := values j
    simp only [List.map_append,sumList_append,List.map_cons,sumList_cons,add] at eq
    simp [difference,addEffect,wordEffect,a,spineEffect,List.map_append,sumList_append,add]
    change ((v.root.2 j : Int) - (u.root.2 j : Int)) + _ = (x j : Int) - (u.root.2 j : Int)
    omega

def Generated (P : Effect d → Prop) (e : Effect d) : Prop :=
  ∃ es : List (Effect d), (∀ a ∈ es, P a) ∧ wordEffect es = e

namespace Generated

theorem zero (P : Effect d → Prop) : Generated P (fun _ => 0) :=
  ⟨[],by simp,by funext j; simp [wordEffect]⟩

theorem singleton {P : Effect d → Prop} (h : P e) : Generated P e :=
  ⟨[e],by simpa,by funext j; simp [wordEffect]⟩

theorem add {P : Effect d → Prop} {a b : Effect d} (h : Generated P a) (k : Generated P b) :
    Generated P (addEffect a b) := by
  obtain ⟨as,hs,eqA⟩ := h
  obtain ⟨bs,ks,eqB⟩ := k
  refine ⟨as ++ bs, ?_, by rw [wordEffect_append,eqA,eqB]⟩
  intro e he
  exact (List.mem_append.mp he).elim (hs e) (ks e)

theorem mono {P R : Effect d → Prop} (h : Generated P e) (inc : ∀ a, P a → R a) :
    Generated R e := by
  obtain ⟨es,all,eq⟩ := h
  exact ⟨es,fun a ha => inc a (all a ha),eq⟩

theorem word {P : Effect d → Prop} (es : List (Effect d)) (h : ∀ e ∈ es, Generated P e) :
    Generated P (wordEffect es) := by
  induction es with
  | nil => exact zero P
  | cons e es ih =>
    rw [wordEffect_cons]
    exact (h e (by simp)).add (ih (fun f hf => h f (by simp [hf])))

theorem bind {P R : Effect d → Prop} (h : Generated P e) (inc : ∀ a, P a → Generated R a) :
    Generated R e := by
  obtain ⟨es,all,rfl⟩ := h
  exact word es (fun a ha => inc a (all a ha))

end Generated

def RestrictedClosed (S : System Q d) (allow : Tree d Q → Prop) (e : Effect d) : Prop :=
  ∃ p w, EffectWalk (RestrictedSpine S allow) p p w ∧ wordEffect w = e

theorem RestrictedClosed.mono {S : System Q d} {a b : Tree d Q → Prop} {e : Effect d}
    (inc : ∀ t, a t → b t) (h : RestrictedClosed S a e) : RestrictedClosed S b e := by
  obtain ⟨p,w,walk,eq⟩ := h
  exact ⟨p,w,walk.mono (fun _ _ _ h => h.mono inc),eq⟩

theorem Tree.Pruning.restricted_difference {S : System Q d} {t u : Tree d Q}
    (h : t.Pruning u) (validT : t.Valid S) (validU : u.Valid S) :
    Generated (RestrictedClosed S (fun v => v.weight < t.weight)) (difference t.root.2 u.root.2) := by
  let m₁ (v w : Tree d Q) := v.Valid S → w.Valid S →
    Generated (RestrictedClosed S (fun r => r.weight < v.weight)) (difference v.root.2 w.root.2)
  let m₂ (vs ws : List (Tree d Q)) :=
    (∀ v ∈ vs, v.Valid S) → (∀ w ∈ ws, w.Valid S) →
    Generated (RestrictedClosed S (fun r => ∃ v ∈ vs, r.weight < v.weight))
      (difference (sumList (vs.map (fun v => v.root.2))) (sumList (ws.map (fun w => w.root.2))))
  refine Tree.Pruning.rec (motive_1 := fun v w _ => m₁ v w)
    (motive_2 := fun vs ws _ => m₂ vs ws) ?_ ?_ ?_ ?_ h validT validU
  · intro ts us τ z x y _ ih vx vy
    rw [Tree.Valid] at vx vy
    have eq : difference x y =
        difference (sumList (ts.map (fun v => v.root.2))) (sumList (us.map (fun w => w.root.2))) := by
      funext j
      have hx := vx.2.2.1 j
      have hy := vy.2.2.1 j
      simp only [difference]
      omega
    change Generated _ (difference x y)
    rw [eq]
    exact (ih vx.2.2.2 vy.2.2.2).mono (fun _ h => h.mono (fun _ ⟨_,mem,small⟩ =>
      Nat.lt_trans small (Tree.child_size_lt mem)))
  · intro t v u below state _ ih vv vu
    obtain ⟨w,ctx,he⟩ := below.restricted_spine vv
    have closed : RestrictedClosed S (fun r => r.weight < v.weight) (difference v.root.2 t.root.2) :=
      ⟨v.root.1,w,state ▸ ctx,he⟩
    have eq : difference v.root.2 u.root.2 =
        addEffect (difference v.root.2 t.root.2) (difference t.root.2 u.root.2) := by
      funext j
      simp only [difference,addEffect]
      omega
    change Generated _ (difference v.root.2 u.root.2)
    rw [eq]
    exact (Generated.singleton closed).add ((ih (below.valid vv) vu).mono
      (fun _ h => h.mono (fun _ small => Nat.lt_of_lt_of_le small below.size_le)))
  · intro _ _
    exact Generated.zero _
  · intro x y xs ys _ _ one rest hx hy
    let allowed := fun r : Tree d Q => ∃ v ∈ x::xs, r.weight < v.weight
    have a : Generated (RestrictedClosed S allowed) (difference x.root.2 y.root.2) :=
      (one (hx x (by simp)) (hy y (by simp))).mono
      (fun _ h => h.mono (fun _ small => ⟨x,List.mem_cons_self,small⟩))
    have b : Generated (RestrictedClosed S allowed)
        (difference (sumList (xs.map (fun v => v.root.2))) (sumList (ys.map (fun w => w.root.2)))) :=
      (rest (fun v hv => hx v (by simp [hv])) (fun w hw => hy w (by simp [hw]))).mono
      (fun _ h => h.mono (fun _ ⟨v,mem,hv⟩ => ⟨v,List.mem_cons_of_mem _ mem,hv⟩))
    change Generated _ (difference (sumList (x.root.2 :: xs.map (fun v => v.root.2)))
      (sumList (y.root.2 :: ys.map (fun w => w.root.2))))
    rw [sumList_cons,sumList_cons]
    have eq : difference (add x.root.2 (sumList (xs.map (fun v => v.root.2))))
        (add y.root.2 (sumList (ys.map (fun w => w.root.2)))) =
        addEffect (difference x.root.2 y.root.2)
          (difference (sumList (xs.map (fun v => v.root.2))) (sumList (ys.map (fun w => w.root.2)))) := by
      funext j
      simp only [difference,add,addEffect,Int.natCast_add]
      omega
    rw [eq]
    exact a.add b

end AckermannBVASS
