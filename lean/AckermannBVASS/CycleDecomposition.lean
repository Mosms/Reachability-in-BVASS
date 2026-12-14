import AckermannBVASS.CycleTours

namespace AckermannBVASS

/-- Record the source of each edge. The last target is stored in the index. -/
inductive WalkWithSources (E : Q → Q → Effect d → Prop) :
    Q → Q → List (Effect d) → List Q → Prop where
  | nil : WalkWithSources E p p [] []
  | cons : E p q a → WalkWithSources E q r w vs → WalkWithSources E p r (a::w) (p::vs)

theorem EffectWalk.record_sources {E : Q → Q → Effect d → Prop} (h : EffectWalk E p q w) :
    ∃ vs, WalkWithSources E p q w vs := by
  induction h with
  | nil => exact ⟨[],.nil⟩
  | cons edge _ ih =>
    obtain ⟨vs,walk⟩ := ih
    exact ⟨_,.cons edge walk⟩

theorem WalkWithSources.forget {E : Q → Q → Effect d → Prop} (h : WalkWithSources E p q w vs) :
    EffectWalk E p q w := by
  induction h with
  | nil => exact .nil
  | cons edge _ ih => exact .cons edge ih

theorem WalkWithSources.length {E : Q → Q → Effect d → Prop} (h : WalkWithSources E p q w vs) :
    w.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Cutting at a source leaves a nonempty suffix. -/
theorem WalkWithSources.cut {E : Q → Q → Effect d → Prop} (h : WalkWithSources E p q w vs)
    (v : Q) (mem : v ∈ vs) :
    ∃ u z, w = u++z ∧ z ≠ [] ∧ EffectWalk E p v u ∧ EffectWalk E v q z := by
  induction h with
  | nil => cases mem
  | @cons p q a r w vs edge walk ih =>
    rcases List.mem_cons.mp mem with rfl | mem'
    · exact ⟨[],_,rfl,List.cons_ne_nil _ _,.nil,.cons edge walk.forget⟩
    · obtain ⟨u,z,eq,nonempty,pre,post⟩ := ih mem'
      exact ⟨a::u,z,by rw [eq];rfl,nonempty,.cons edge pre,post⟩

/-- Erase a cycle whose end is a repeated edge source. Both the erased
    part and the shortened walk are shorter than the original closed walk. -/
theorem WalkWithSources.erase_cycle {E : Q → Q → Effect d → Prop}
    (h : WalkWithSources E p q w vs) (duplicate : ¬ vs.Nodup) :
    ∃ v pre cycle post,
      w = pre++cycle++post ∧ cycle ≠ [] ∧ post ≠ [] ∧
      EffectWalk E p v pre ∧ EffectWalk E v v cycle ∧ EffectWalk E v q post := by
  classical
  induction h with
  | nil => exact False.elim (duplicate List.nodup_nil)
  | @cons p q a r w vs edge walk ih =>
    by_cases present : p ∈ vs
    · obtain ⟨u,z,eq,nonempty,start,finish⟩ := walk.cut p present
      exact ⟨p,[],a::u,z,by simp [eq],List.cons_ne_nil _ _,nonempty,.nil,.cons edge start,finish⟩
    · have remaining : ¬ vs.Nodup := fun hn => duplicate (List.nodup_cons.mpr ⟨present,hn⟩)
      obtain ⟨v,pre,cycle,post,eq,nonempty,tail,start,loop,finish⟩ := ih remaining
      exact ⟨v,a::pre,cycle,post,by rw [eq];rfl,
        nonempty,tail,.cons edge start,loop,finish⟩

/-- Any closed effect is a sum of effects of closed walks of at most q
    edges. The short walks themselves have actual control witnesses. -/
theorem short_cycles_generate {E : Fin q → Fin q → Effect d → Prop}
    {p : Fin q} {w : List (Effect d)} (walk : EffectWalk E p p w) :
    ∃ pieces : List (List (Effect d)), wordEffect pieces.flatten = wordEffect w ∧
      ∀ z ∈ pieces, z.length ≤ q ∧ ∃ v, EffectWalk E v v z := by
  induction wlen : w.length using Nat.strongRecOn generalizing w p with
  | ind n ih =>
    by_cases short : w.length ≤ q
    · exact ⟨[w],by simp, fun z hz => by
        have eq := List.mem_singleton.mp hz
        subst z
        exact ⟨short,p,walk⟩⟩
    · obtain ⟨vs,recWalk⟩ := walk.record_sources
      have duplicate : ¬ vs.Nodup := by
        intro h
        have incl : vs ⊆ List.finRange q := fun v _ => List.mem_finRange v
        have le := h.length_le_of_subset incl
        rw [← recWalk.length,List.length_finRange] at le
        exact short le
      obtain ⟨v,a,c,b,whole,nonempty,suffix,pre,cycle,post⟩ := recWalk.erase_cycle duplicate
      have lenEq : a.length+c.length+b.length = n := by simpa [whole,Nat.add_assoc] using wlen
      have cpos : 0 < c.length := List.length_pos_iff.mpr nonempty
      have bpos : 0 < b.length := List.length_pos_iff.mpr suffix
      have lc : c.length < n := by omega
      have lab : (a++b).length < n := by simp; omega
      obtain ⟨P,hP,sp⟩ := ih _ lc cycle rfl
      obtain ⟨R,hR,sr⟩ := ih _ lab (pre.append post) rfl
      refine ⟨P++R,?_,fun z hz => (List.mem_append.mp hz).elim (sp z) (sr z)⟩
      rw [List.flatten_append,wordEffect_append,hP,hR,whole,wordEffect_append,wordEffect_append,
        wordEffect_append]
      funext j
      simp only [addEffect]
      omega

end AckermannBVASS
