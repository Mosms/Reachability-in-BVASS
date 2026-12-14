import BoxInduction
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows Trees Siblings Inventory Dimension Restrict
open Marks Patterns Rank

variable {d B q : Nat} {S : PlainSystem Nat d}
theorem box_list {r : Transition Nat d} (m : r ∈ S.rules)
    (ts : List (Nat × Vec d)) (states : ts.map (fun t => t.1) = r.children)
    (eq : equation r.update (zero d) (ts.map (fun t => t.2)) x)
    (kids : ∀ t ∈ ts, InBox B q S t.1 t.2)
    (bound : ∀ i, x i ≤ B) : InBox B q S r.target x := by
  obtain ⟨v,l,rfl⟩ := pack_vec x bound
  refine ⟨v,l,rfl,?_⟩
  intro t b g
  have h (i : Nat) (a : i < ts.length) := kids _ (List.getElem_mem (l := ts) a)
  let f := fun i => if a : i < ts.length then Classical.choose (h i a) else 0
  have spec (i) (a : i < ts.length) : f i < width d B ∧
      unpack d B (f i) = ts[i].2 ∧ marked (width d B) t ts[i].1 (f i) := by
    unfold f; rw [dite_eq_left a]
    obtain ⟨u,y,z⟩ := Classical.choose_spec (h i a)
    exact ⟨u,y,z _ b g⟩
  obtain ⟨c,hc,e⟩ := pack_digits _ (width_pos d B) ts.length f (fun i a => (spec i a).1)
  have len : r.children.length = ts.length := by rw [← states,List.length_map]
  apply g _ m _ l c (by rw [len]; exact hc)
  · intro i a
    have y := spec i (by omega)
    simp only [← states,List.getElem_map,e i (by omega)]
    exact y.2.2
  have rep : childrenVec d B c r.children.length = ts.map (fun t => t.2) := by
    rw [len]
    apply List.ext_getElem
    · simp [childrenVec]
    intro i a _
    have z : i < ts.length := by simpa [childrenVec] using a
    simp [childrenVec,e i z,(spec i z).2.1]
  rw [rep]; exact eq


open Arity
def boxMeaning (B q : Nat) (S : PlainSystem Nat d) : Arity.State Nat → Vec d → Prop
  | .inl p,x => InBox B q S p x
  | .inr ps,x => ∃ ys : List (Nat × Vec d), ys.map Prod.fst = ps ∧
      (∀ y ∈ ys, InBox B q S y.1 y.2) ∧ x = sumList (ys.map Prod.snd)

theorem box_split {a : Transition (Arity.State Nat) d} {x : Vec d}
    (mem : a ∈ (splitRules S).rules) (ys : List (Arity.State Nat × Vec d))
    (cs : ys.map Prod.fst = a.children) (ih : ∀ z ∈ ys, boxMeaning B q S z.1 z.2)
    (eq : equation a.update (zero d) (ys.map Prod.snd) x) (sz : norm x ≤ B) :
    boxMeaning B q S a.target x := by
    obtain ⟨r,hr,rfl | ⟨ps,_,rfl⟩⟩ := (split_mem ..).mp mem
    · cases ys with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | cons => simp [Arity.top] at cs
        | nil =>
          obtain ⟨u,v⟩ := y
          simp only [Arity.top,List.map_cons,List.map_nil,List.cons.injEq,and_true] at cs
          subst u
          obtain ⟨ts,states,ok,rfl⟩ := ih _ (List.mem_cons_self)
          exact box_list hr ts states (fun j => by simpa [Arity.top,sumList] using eq j) ok (fun i => Nat.le_trans (norm_covers _ i) sz)
    · cases ps with
      | nil =>
        simp [aux] at cs
        subst ys
        exact ⟨[],rfl,by simp,funext fun j => by
          have := eq j
          simp [aux,sumList,zero] at this ⊢
          omega⟩
      | cons p ps =>
        match ys with
        | [⟨u,v⟩,⟨w,t⟩] =>
          simp [aux] at cs
          obtain ⟨rfl,rfl⟩ := cs
          have ok : InBox B q S p v := ih _ List.mem_cons_self
          obtain ⟨ts,states,all,rfl⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
          refine ⟨(p,v)::ts,by simp [states],?_,funext fun j => ?_⟩
          · intro y hy
            rcases List.mem_cons.mp hy with rfl | mem
            · exact ok
            · exact all y mem
          · have := eq j
            simp [aux,sumList,zero] at this ⊢
            omega
        | [] | [_] | _::_::_::_ => simp [aux] at cs


theorem box_prepare (S : PlainSystem Nat d) (p B q : Nat) :
    ClosedAt B (prepare d S p) (fun i => boxMeaning B q S
      (readState (support (splitRules S) (.inl p)) (.inl p) i)) := by
  intro t m v x a sz L e c b
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
  obtain rfl := (Rows.point_spec ..).mp a.sound
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  let f := readState (support (splitRules S) (.inl p)) (.inl p)
  have res := recover (splitRules S) (.inl p) r hr
  have g := congrArg Transition.children res
  change boxMeaning B q S (rename f (rename (Arity.number (support (splitRules S) (.inl p))) r)).target x
  rw [res]
  apply box_split hr (L.map fun z => (f z.1,z.2)) _ _ _ sz
  · rw [List.map_map]
    have l := (congrArg (List.map f) e).trans g
    rw [List.map_map] at l; exact l
  · intro z m; obtain ⟨i,l,rfl⟩ := List.mem_map.mp m; exact c i l
  rw [List.map_map]; exact b

end AckermannBVASS.ClockTM
