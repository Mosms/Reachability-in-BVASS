import Schemes
namespace AckermannBVASS.Scheme

variable (V : OrdinaryVASS d)

def zeroRank := V.shortCycles.all fun c => effectEq (wordEffect c.2) (fun _ => 0)

theorem unchanged (ok : zeroRank V = true) {p : Fin V.states}
    (walk : EffectWalk V.edge p p w) (tr : Trace x w y) : y = x := by
  obtain ⟨pieces,eq,each⟩ := short_cycles_generate walk
  rw [tr.output,← eq]
  clear walk tr eq
  induction pieces with
  | nil => funext j; simp [addEffect,wordEffect]
  | cons a pieces ih =>
    obtain ⟨size,v,hv⟩ := each a List.mem_cons_self
    have h : wordEffect a = fun _ => 0 := (effectEq_correct ..).mp
      (List.all_eq_true.mp ok (v,a) ((V.shortCycles_correct ..).mpr ⟨size,hv⟩))
    have e := ih (fun z hz => each z (List.mem_cons_of_mem _ hz))
    rw [List.flatten_cons,wordEffect_append,h]
    funext j
    simpa only [addEffect,Int.zero_add] using congrFun e j

theorem shorten (ok : zeroRank V = true) {p r : Fin V.states}
    (walk : EffectWalk V.edge p r w) (tr : Trace x w y) :
    ∃ u, EffectWalk V.edge p r u ∧ Trace x u y ∧ u.length < V.states := by
  have aux : ∃ L : List (Fin V.states), L.Nodup ∧ p ∈ L ∧ ∀ a ∈ L,
      ∃ z u v, EffectWalk V.edge p a u ∧ Trace x u z ∧
        EffectWalk V.edge a r v ∧ Trace z v y ∧ v.length < L.length := by
    induction walk generalizing x with
    | @nil p =>
      cases tr with
      | nil h =>
        refine ⟨[p],by simp,List.mem_cons_self,?_⟩
        intro a ha
        obtain rfl := List.mem_singleton.mp ha
        exact ⟨_,_,_,.nil,.nil h,.nil,.nil h,by simp⟩
    | @cons p s a r w e tail ih =>
      cases tr with
      | cons hx t =>
        obtain ⟨L,nd,mem,paths⟩ := ih t
        by_cases h : p ∈ L
        · refine ⟨L,nd,h,?_⟩
          intro b hb
          obtain ⟨z,u,v,go,gt,back,bt,lt⟩ := paths b hb
          exact ⟨z,_,v,.cons e go,.cons hx gt,back,bt,lt⟩
        refine ⟨p::L,List.nodup_cons.mpr ⟨h,nd⟩,List.mem_cons_self,?_⟩
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · obtain ⟨z,u,v,go,gt,back,bt,lt⟩ := paths s mem
          obtain rfl := unchanged V ok go gt
          exact ⟨_,_,_,.nil,.nil hx,.cons e back,.cons hx bt,by simpa using lt⟩
        · obtain ⟨z,u,v,go,gt,back,bt,lt⟩ := paths b hb
          exact ⟨z,_,v,.cons e go,.cons hx gt,back,bt,by simp; omega⟩
  obtain ⟨L,nd,mem,paths⟩ := aux
  obtain ⟨z,u,v,go,gt,back,bt,lt⟩ := paths p mem
  obtain rfl := unchanged V ok go gt
  have le := nd.length_le_of_subset (show L ⊆ List.finRange V.states from fun _ _ => List.mem_finRange _)
  rw [List.length_finRange] at le
  exact ⟨v,back,bt,by omega⟩

theorem zero_complete (ok : zeroRank V = true) (le : V.states ≤ K) : Complete V K := by
  intro p r x y path
  obtain ⟨w,walk,tr⟩ := V.path_executes_iff.mp path
  obtain ⟨u,go,t,lt⟩ := shorten V ok walk tr
  refine ⟨[⟨u,false⟩],(legal_cons ..).mpr ⟨r,go,.inl rfl,by simp [legal]⟩,
    by simp; omega,?_,Realizes.cons (k := 0) (.inr rfl) ?_ .nil⟩
  · intro b hb
    obtain rfl := List.mem_singleton.mp hb
    exact Nat.le_trans (Nat.le_of_lt lt) le
  · simpa [copies] using t

end AckermannBVASS.Scheme
