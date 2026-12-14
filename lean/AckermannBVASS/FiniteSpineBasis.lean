import AckermannBVASS.RestrictedSpines
import AckermannBVASS.CycleInventory

namespace AckermannBVASS

def ShortSmallCycle (S : System (Fin q) d) (H : Nat) (e : Effect d) : Prop :=
  ∃ p w, w.length ≤ q ∧ EffectWalk (RestrictedSpine S (fun t => t.height ≤ H)) p p w ∧
    wordEffect w = e

theorem RestrictedClosed.realise {S : System Q d} {a : Tree d Q → Prop} {e : Effect d}
    (h : RestrictedClosed S a e) : ClosedContextEffect S e := by
  obtain ⟨p,w,walk,rfl⟩ := h
  let x : Vec d := fun _ => wordMagnitude w
  let y : Vec d := fun j => ((intVec x) j + wordEffect w j).toNat
  have trace := trace_from_wordMagnitude w (intVec x) (fun _ => Int.le_refl _)
  have vec : intVec y = addEffect (intVec x) (wordEffect w) := by
    funext j
    exact Int.toNat_of_nonneg (trace.prefixSafe w [] (by simp) j)
  refine ⟨p,x,y,Context.executes_iff.mpr ⟨w,walk.mono (fun _ _ _ h => h.forget),vec ▸ trace⟩,?_⟩
  funext j
  have eq := congrFun vec j
  simp only [intVec,addEffect] at eq
  simp only [difference]
  omega

theorem ClosedContextEffect.restricted {S : System Q d} {e : Effect d}
    (h : ClosedContextEffect S e) : RestrictedClosed S (fun _ => True) e := by
  obtain ⟨p,x,y,ctx,rfl⟩ := h
  obtain ⟨w,walk,trace⟩ := Context.executes_iff.mp ctx
  refine ⟨p,w,walk.mono (fun _ _ _ h => h.restrict_true),?_⟩
  funext j
  have eq := congrFun trace.output j
  simp only [difference,intVec,addEffect] at eq ⊢
  omega

private theorem restricted_bounded {S : System Q d} {e : Effect d}
    (h : RestrictedClosed S (fun _ => True) e) :
    ∃ n, RestrictedClosed S (fun t => t.weight < n) e := by
  obtain ⟨p,w,walk,eq⟩ := h
  obtain ⟨n,walk⟩ := boundedWalk walk
  exact ⟨n,p,w,walk,eq⟩
where
  boundedWalk {p q : Q} {w : List (Effect d)} (walk : EffectWalk (RestrictedSpine S (fun _ => True)) p q w) :
      ∃ n, EffectWalk (RestrictedSpine S (fun t => t.weight < n)) p q w := by
    induction walk with
    | nil => exact ⟨0,.nil⟩
    | @cons p q a r w edge _ ih =>
      obtain ⟨n,tail⟩ := ih
      obtain ⟨τ,X,z,L,R,rule,lab,target,states,sides,eq⟩ := edge
      let N := max (sizeOf (L ++ R)) n
      have first : RestrictedSpine S (fun t => t.weight < N) p q a := by
        refine ⟨τ,X,z,L,R,rule,lab,target,states,?_,eq⟩
        intro t mem
        exact ⟨(sides t mem).1,Nat.lt_of_lt_of_le (List.sizeOf_lt_of_mem mem) (Nat.le_max_left ..)⟩
      exact ⟨N,.cons first (tail.mono (fun _ _ _ h =>
        h.mono (fun _ ht => Nat.lt_of_lt_of_le ht (Nat.le_max_right ..))))⟩

def smallHeight (d q W : Nat) : Nat := (max 2 (max q (max 0 W)))^(12*2^d)

theorem prune_side_zero {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W) {t : Tree d (Fin q)} (valid : t.Valid S) :
    ∃ u, t.Pruning u ∧ u.Valid S ∧ u.root.1 = t.root.1 ∧ u.height ≤ smallHeight d q W := by
  obtain ⟨u,h,validU,_,height⟩ := pruning_bound d q S W pos loss t (zero d) valid
    (fun _ => Nat.zero_le _)
  have unchanged : ∀ {v w : Tree d (Fin q)}, v.Pruning w → v.root.1 = w.root.1 := by
    intro v w pr
    refine Tree.Pruning.rec (motive_1 := fun v w _ => v.root.1 = w.root.1)
      (motive_2 := fun _ _ _ => True) ?_ ?_ trivial (fun _ _ _ _ => trivial) pr
    · intros
      rfl
    · intro v t u _ eq _ ih
      exact eq.symm.trans ih
  have hz : norm (zero d) = 0 := by
    unfold norm
    rw [RecordTree.foldl_maximum,Nat.max_eq_right (Nat.zero_le _)]
    apply Nat.eq_zero_of_le_zero
    exact RecordTree.maximum_le (by simp [List.mem_ofFn,zero])
  exact ⟨u,h,validU,(unchanged h).symm,by simpa [smallHeight,hz] using height⟩

private theorem prune_list {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W) (ts : List (Tree d (Fin q)))
    (available : ∀ t ∈ ts, t.Valid S ∧ t.weight < n+1) :
    ∃ us : List (Tree d (Fin q)), us.map (fun t => t.root.1) = ts.map (fun t => t.root.1) ∧
      (∀ u ∈ us, u.Valid S ∧ u.height ≤ smallHeight d q W) ∧
      Generated (RestrictedClosed S (fun t => t.weight < n))
        (difference (sumList (ts.map (fun t => t.root.2))) (sumList (us.map (fun u => u.root.2)))) := by
  induction ts with
  | nil => exact ⟨[],rfl,by simp,Generated.zero _⟩
  | cons t ts ih =>
    have ht := available t (by simp)
    obtain ⟨u,pr,valid,state,height⟩ := prune_side_zero pos loss ht.1
    obtain ⟨us,states,bounded,generated⟩ := ih (fun v hv => available v (by simp [hv]))
    refine ⟨u::us,by simp [state,states],?_,?_⟩
    · intro r hr
      exact (List.mem_cons.mp hr).elim (fun h => h ▸ ⟨valid,height⟩) (bounded r)
    · have g := (pr.restricted_difference ht.1 valid).mono (R := RestrictedClosed S (fun t => t.weight < n))
        (fun _ h => h.mono (fun _ smaller => Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ ht.2)))
      have eq : difference (sumList ((t::ts).map (fun t => t.root.2)))
          (sumList ((u::us).map (fun u => u.root.2))) =
          addEffect (difference t.root.2 u.root.2)
            (difference (sumList (ts.map (fun t => t.root.2))) (sumList (us.map (fun u => u.root.2)))) := by
        funext j
        simp only [List.map_cons,sumList_cons,difference,addEffect,add,Int.natCast_add]
        omega
      rw [eq]
      exact g.add generated

private theorem prune_edge {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W)
    (edge : RestrictedSpine S (fun t => t.weight < n+1) p r a) :
    ∃ b, RestrictedSpine S (fun t => t.height ≤ smallHeight d q W) p r b ∧
      Generated (RestrictedClosed S (fun t => t.weight < n)) (fun j => a j - b j) := by
  obtain ⟨τ,X,z,L,R,rule,lab,target,states,sides,rfl⟩ := edge
  obtain ⟨L',lStates,lValid,lEffect⟩ := prune_list pos loss L
    (fun t ht => sides t (List.mem_append_left _ ht))
  obtain ⟨R',rStates,rValid,rEffect⟩ := prune_list pos loss R
    (fun t ht => sides t (List.mem_append_right _ ht))
  refine ⟨spineEffect τ z (L' ++ R'),⟨τ,X,z,L',R',rule,lab,target,?_ ,?_ ,rfl⟩,?_⟩
  · simpa [lStates,rStates] using states
  · intro t ht
    exact (List.mem_append.mp ht).elim (lValid t) (rValid t)
  · have eq : (fun j => spineEffect τ z (L++R) j - spineEffect τ z (L'++R') j) =
        addEffect (difference (sumList (L.map (fun t => t.root.2))) (sumList (L'.map (fun t => t.root.2))))
          (difference (sumList (R.map (fun t => t.root.2))) (sumList (R'.map (fun t => t.root.2)))) := by
      funext j
      simp only [spineEffect,List.map_append,sumList_append,add,Int.natCast_add,difference,addEffect]
      omega
    rw [eq]
    exact lEffect.add rEffect

private theorem prune_walk {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W)
    (walk : EffectWalk (RestrictedSpine S (fun t => t.weight < n+1)) p r w) :
    ∃ v, v.length = w.length ∧
      EffectWalk (RestrictedSpine S (fun t => t.height ≤ smallHeight d q W)) p r v ∧
      Generated (RestrictedClosed S (fun t => t.weight < n)) (fun j => wordEffect w j - wordEffect v j) := by
  induction walk with
  | nil => exact ⟨[],rfl,.nil,Generated.zero _⟩
  | @cons p q a r w edge _ ih =>
    obtain ⟨b,newEdge,edgeEffect⟩ := prune_edge pos loss edge
    obtain ⟨v,len,newWalk,walkEffect⟩ := ih
    refine ⟨b::v,by simp [len],.cons newEdge newWalk,?_⟩
    have eq : (fun j => wordEffect (a::w) j - wordEffect (b::v) j) =
        addEffect (fun j => a j - b j) (fun j => wordEffect w j - wordEffect v j) := by
      funext j
      simp only [wordEffect_cons,addEffect]
      omega
    rw [eq]
    exact edgeEffect.add walkEffect

theorem small_cycles_generate {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W) {e : Effect d} (closed : ClosedContextEffect S e) :
    Generated (ShortSmallCycle S (smallHeight d q W)) e := by
  obtain ⟨n,restricted⟩ := restricted_bounded closed.restricted
  clear closed
  induction n using Nat.strongRecOn generalizing e with
  | ind n ih =>
    obtain ⟨p,w,walk,rfl⟩ := restricted
    obtain ⟨pieces,eq,each⟩ := short_cycles_generate walk
    rw [← eq]
    clear eq walk
    induction pieces with
    | nil => exact Generated.zero _
    | cons c cs tail =>
      obtain ⟨short,r,one⟩ := each c (by simp)
      have hc : Generated (ShortSmallCycle S (smallHeight d q W)) (wordEffect c) := by
        cases n with
        | zero =>
          have gone := one.mono (F := RestrictedSpine S (fun t => t.height ≤ smallHeight d q W))
            (fun _ _ _ h => h.mono (fun _ ht => False.elim (Nat.not_lt_zero _ ht)))
          exact Generated.singleton ⟨r,c,short,gone,rfl⟩
        | succ n =>
          obtain ⟨v,len,replaced,smaller⟩ := prune_walk pos loss one
          have diff := smaller.bind (fun a ha => ih n (Nat.lt_succ_self n) ha)
          have gen : Generated (ShortSmallCycle S (smallHeight d q W)) (wordEffect v) :=
            Generated.singleton ⟨r,v,len.symm ▸ short,replaced,rfl⟩
          have eq : wordEffect c = addEffect (fun j => wordEffect c j - wordEffect v j) (wordEffect v) := by
            funext j
            simp only [addEffect]
            omega
          rw [eq]
          exact diff.add gen
      rw [List.flatten_cons,wordEffect_append]
      exact hc.add (tail (fun u hu => each u (by simp [hu])))

theorem context_monoid_small_cycles {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W) (e : Effect d) :
    ClosedContextMonoid S e ↔ Generated (ShortSmallCycle S (smallHeight d q W)) e := by
  constructor
  · intro all
    exact Generated.bind all (fun _ ha => small_cycles_generate pos loss ha)
  · intro all
    exact all.mono (fun _ ⟨p,w,_,walk,eq⟩ => RestrictedClosed.realise ⟨p,w,walk,eq⟩)

theorem root_plus_monoid_small_cycles {S : System (Fin q) d} (pos : 1 ≤ W)
    (loss : maxNegative (S := S) W) (p : Fin q) (z : Effect d) :
    (∃ x, Reach S p x ∧ ∃ e, ClosedContextMonoid S e ∧ z = addEffect (intVec x) e) ↔
    (∃ t : Tree d (Fin q), t.Valid S ∧ t.root.1 = p ∧ t.height ≤ smallHeight d q W ∧
      ∃ g, Generated (ShortSmallCycle S (smallHeight d q W)) g ∧ z = addEffect (intVec t.root.2) g) := by
  constructor
  · rintro ⟨x,⟨t,root,valid⟩,e,monoid,rfl⟩
    obtain ⟨u,pr,validU,state,height⟩ := prune_side_zero pos loss valid
    have delta := (context_monoid_small_cycles pos loss _).mp (pr.closed_difference valid validU)
    have all := delta.add ((context_monoid_small_cycles pos loss e).mp monoid)
    refine ⟨u,validU,state.trans (congrArg Prod.fst root),height,_,all,?_⟩
    funext j
    have values := congrFun (congrArg Prod.snd root) j
    change t.root.2 j = x j at values
    simp only [addEffect,intVec,difference]
    omega
  · rintro ⟨u,valid,state,_,g,generated,eq⟩
    exact ⟨u.root.2,⟨u,Prod.ext state rfl,valid⟩,g,
      (context_monoid_small_cycles pos loss g).mpr generated,eq⟩

end AckermannBVASS
