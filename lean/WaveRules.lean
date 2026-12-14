import SparseLayers
namespace AckermannBVASS.Joint.Effective.Geometric
open Rows Rank Trees Relations Spine SideLayers Dimension
variable {T : Table D d q} {A : Sets D d q} {W K : Nat} {le : d ≤ D}
local notation "G" => grammar (system T) (Z A)
local notation "L" => waves T A W K le

def feeds (T : Table D d q) (F : Sets D d q) := effects (extendRows T id F)

theorem feeds_iff (T : Table D d q) (F : Sets D d q) (p r : Fin q) (a : Effect d) :
    feeds T F p r a ↔ Rank.rule (system T) [p] r a ∨ ∃ i b v,
      (Rank.rule (system T) [p,i] r b ∨ Rank.rule (system T) [i,p] r b) ∧
      (F i).atVec v ∧ a = addEffect b (intVec v) := by
  simp only [feeds,← singles_spec,← twins_spec,effects,extendRows,List.mem_append,
    List.mem_flatMap,List.mem_finRange,true_and,List.mem_map,id_eq]
  constructor
  · rintro ⟨_,mem,h,g,w,ok,rfl⟩
    rcases mem with mem | ⟨i,u,mem,rfl⟩
    · exact .inl ⟨_,mem,h,g,w,ok,rfl⟩
    simp only [joinSide,Form.post_spec,Form.action_spec] at ok
    obtain ⟨b,hb,v,hv,sum⟩ := ok
    refine .inr ⟨i,_,v,⟨_,mem,h,g,b,hb,rfl⟩,hv,?_⟩
    funext j; have := sum j
    simp only [joinSide,addEffect,intVec,Int.add_zero] at this ⊢; omega
  · rintro (⟨t,mem,h,g,w,ok,rfl⟩ | ⟨i,_,v,⟨t,mem,h,g,b,hb,rfl⟩,hv,rfl⟩)
    · exact ⟨t,.inl mem,h,g,w,ok,rfl⟩
    refine ⟨_,.inr ⟨i,t,mem,rfl⟩,h,g,add b v,?_,?_⟩
    · simp only [joinSide,Form.post_spec,Form.action_spec]
      exact ⟨b,hb,v,hv,fun j => by simp [add]⟩
    funext j; simp [joinSide,addEffect,intVec,add,Int.add_assoc]

def Safe (T : Table D d q) (F : Sets D d q) :=
  ∀ p x, Z F p x → Reach (system T) p x

theorem feeds_safe {F : Sets D d q} (h : Safe T F) (e : feeds T F p r a) : Tail.edge T p r a := by
  rcases (feeds_iff ..).mp e with u | ⟨i,b,v,g,f,rfl⟩
  · exact .inl u
  exact .inr ⟨_,_,_,g,.start (.inl (h i v f)),rfl⟩

structure WaveData (T : Table D d q) (A : Sets D d q) (W K : Nat) : Prop where
  safe : Safe T A
  rank : Bound T 1
  cost : ∀ F : Sets D d q, ∀ t ∈ extendRows T id F, ∀ i, -(W : Int) ≤ t.edge.update i
  sample : ∀ F : Sets D d q, Safe T F → (∀ p x, Z A p x → Z F p x) →
    ∃ a, Samples T (feeds T F) W a K

theorem wave_step (h : WaveData T A W K) (dim : d ≤ D) (n : Nat) :
    Safe T (waves T A W K dim n) ∧ (∀ p x, Z A p x → Z (waves T A W K dim n) p x) ∧
    ∀ r y, Z (waves T A W K dim (n+1)) r y ↔ ∃ p x, Z (waves T A W K dim n) p x ∧ Executes (feeds T (waves T A W K dim n)) p r x y := by
  induction n with
  | zero =>
    have init := seed_spec T (Z A) A (fun _ _ => Iff.rfl)
    have safe : Safe T (waves T A W K dim 0) := fun p x g => Rank.sound h.safe (.start ((init p x).mp g))
    have base : ∀ p x, Z A p x → Z (waves T A W K dim 0) p x := fun p x g => (init p x).mpr (.inl g)
    obtain ⟨a,s⟩ := h.sample _ safe base
    refine ⟨safe,base,fun r y => ?_⟩
    unfold Z
    rw [waves.eq_2,applyTo_spec]
    simp only [sparse_spec dim h.rank s (h.cost _),path_exec,feeds]
  | succ n ih =>
    obtain ⟨safe,base,iff⟩ := ih
    have hs : Safe T (waves T A W K dim (n+1)) := by
      intro p x g
      obtain ⟨r,y,b,u⟩ := (iff p x).mp g
      exact Tail.extend (safe _ _ b) (restrict_exec u (fun _ _ _ => feeds_safe safe))
    have hb : ∀ p x, Z A p x → Z (waves T A W K dim (n+1)) p x :=
      fun p x g => (iff p x).mpr ⟨_,_,base _ _ g,exec_id ..⟩
    obtain ⟨a,s⟩ := h.sample _ hs hb
    refine ⟨hs,hb,fun r y => ?_⟩
    unfold Z
    rw [waves.eq_2,applyTo_spec]
    simp only [sparse_spec dim h.rank s (h.cost _),path_exec,feeds]

end AckermannBVASS.Joint.Effective.Geometric
