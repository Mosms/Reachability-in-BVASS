import Semantic
namespace AckermannBVASS.LabelSplit
open Arity
abbrev Rules (Q : Type) (d : Nat) := List (LabelledRule Q d)
def Used (S : Rules Q d) (r : Transition Q d) (v : Vec d) :=
  ∃ t ∈ S, t.transition = r ∧ t.label.holds v
inductive Derives (S : Rules Q d) : Q → Vec d → Prop where
  | node (r : Transition Q d) (ys : List (Q × Vec d)) (v : Vec d) (hr : Used S r v)
      (states : ys.map Prod.fst = r.children)
      (children : ∀ y ∈ ys, Derives S y.1 y.2)
      (eq : equation r.update v (ys.map Prod.snd) x) : Derives S r.target x


theorem iffReach (S : Rules Q d) (p : Q) (x : Vec d) :
    Reach (labelledSystem S) p x ↔ Derives S p x := by
  constructor
  · apply reach_covered
    intro r v z ts hv ih
    rw [Tree.Valid] at hv
    obtain ⟨⟨X,mem,h⟩,cs,eq,_⟩ := hv
    obtain ⟨t,ht,e⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    refine .node _ (ts.map Tree.root) v ⟨t,ht,rfl,h⟩ (by simpa [Function.comp_def] using cs) ?_
      (by simpa [Function.comp_def] using eq)
    intro y hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    exact ih u hu
  · intro t
    induction t with
    | node r ys v hr states _ eq ih =>
      obtain ⟨t,ht,rfl,h⟩ := hr
      obtain ⟨ts,rfl,all⟩ := collect ys ih
      simp only [List.map_map,Function.comp_def] at states eq
      exact ⟨.node _ v _ ts,rfl,Tree.valid_node
        ⟨_,List.mem_map.mpr ⟨t,ht,rfl⟩,h⟩ states eq all⟩

def splitRules (S : Rules Q d) : Rules (State Q) d :=
  S.flatMap fun r => ⟨top r.transition,r.label⟩ ::
    (tails r.transition.children).map fun ps => ⟨aux d ps,(Rows.point 0 (zero d)).body⟩

theorem split_mem (S : Rules Q d) (a : Transition (State Q) d) (v : Vec d) :
    Used (splitRules S) a v ↔
    ∃ r ∈ S, (top r.transition = a ∧ r.label.holds v) ∨
      ∃ ps ∈ tails r.transition.children, aux d ps = a ∧ v = zero d := by
  constructor
  · rintro ⟨u,hu,rfl,h⟩
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hu
    refine ⟨r,hr,?_⟩
    rcases List.mem_cons.mp mem with rfl | e
    · exact .inl ⟨rfl,h⟩
    obtain ⟨ps,hp,rfl⟩ := List.mem_map.mp e
    exact .inr ⟨ps,hp,rfl,(Rows.point_spec 0 _ _).mp h⟩
  · rintro ⟨r,hr,⟨rfl,h⟩ | ⟨ps,hp,rfl,rfl⟩⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_self⟩,rfl,h⟩
    · exact ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨ps,hp,rfl⟩)⟩,rfl,(Rows.point_spec 0 _ _).mpr rfl⟩

theorem forest {S : Rules Q d} (ys : List (Q × Vec d))
    (avail : ∀ ps ∈ tails (ys.map Prod.fst), Used (splitRules S) (aux d ps) (zero d))
    (ok : ∀ y ∈ ys, Derives (splitRules S) (.inl y.1) y.2) :
    Derives (splitRules S) (.inr (ys.map Prod.fst)) (sumList (ys.map Prod.snd)) := by
  induction ys with
  | nil =>
    exact .node (aux d []) [] (zero d) (avail [] (by simp)) rfl (by simp)
      (fun j => by simp [aux,zero,sumList])
  | cons y ys ih =>
    have recu := ih (fun ps hp => avail ps (by simp [hp])) (fun z hz => ok z (by simp [hz]))
    refine .node (aux d (y.1::ys.map Prod.fst))
      [(.inl y.1,y.2),(.inr (ys.map Prod.fst),sumList (ys.map Prod.snd))]
      (zero d) (avail _ (by simp)) rfl ?_ (fun j => by simp [aux,zero,sumList])
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro z (rfl | rfl)
    · exact ok y (by simp)
    · exact recu

theorem forward {S : Rules Q d} (h : Derives S p x) :
    Derives (splitRules S) (.inl p) x := by
  induction h with
  | node r ys v hr cs _ eq ih =>
    obtain ⟨r,hr,rfl,hv⟩ := hr
    refine .node (top r.transition) [(.inr r.transition.children,sumList (ys.map Prod.snd))]
      v ((split_mem ..).mpr ⟨r,hr,.inl ⟨rfl,hv⟩⟩) rfl ?_ (fun j => by simpa [top,sumList] using eq j)
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    rw [← cs]
    exact forest ys (fun ps hp => (split_mem ..).mpr
      ⟨r,hr,.inr ⟨ps,by rwa [← cs],rfl,rfl⟩⟩) ih

def Meaning (S : Rules Q d) : State Q → Vec d → Prop
  | .inl p,x => Derives S p x
  | .inr ps,x => ∃ ys : List (Q × Vec d), ys.map Prod.fst = ps ∧
      (∀ y ∈ ys, Derives S y.1 y.2) ∧ x = sumList (ys.map Prod.snd)

theorem backward {S : Rules Q d} (h : Derives (splitRules S) p x) :
    Meaning S p x := by
  induction h with
  | @node x a ys val mem cs _ eq ih =>
    obtain ⟨r,hr,⟨rfl,hv⟩ | ⟨ps,_,rfl,rfl⟩⟩ := (split_mem ..).mp mem
    · cases ys with
      | nil => contradiction
      | cons y ys =>
        cases ys with
        | cons => simp [top] at cs
        | nil =>
          obtain ⟨u,v⟩ := y
          simp only [top,List.map_cons,List.map_nil,List.cons.injEq,and_true] at cs
          subst u
          obtain ⟨ts,states,ok,rfl⟩ := ih _ (List.mem_cons_self)
          exact Derives.node _ ts _ ⟨r,hr,rfl,hv⟩ states ok (fun j => by simpa [top,sumList] using eq j)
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
          have ok : Derives S p v := ih _ List.mem_cons_self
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


theorem closure : RootPathFormulaClosure := by
  intro d D q rs le dim p
  let S := splitRules rs
  have bd : ∀ r ∈ S, r.label.BoundedDimension D := by
    intro r hr
    obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp h with rfl | e
    · exact dim u hu
    obtain ⟨ps,_,rfl⟩ := List.mem_map.mp e
    exact (Rows.point D (zero d)).dim
  have bin : Rank.Binary (labelledSystem S) := by
    intro a ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    obtain ⟨u,_,h⟩ := List.mem_flatMap.mp hr
    rcases List.mem_cons.mp h with rfl | e
    · simp [top]
    obtain ⟨ps,_,rfl⟩ := List.mem_map.mp e
    cases ps <;> simp [aux]
  let P : PlainSystem (State (Fin q)) d := ⟨S.map LabelledRule.transition⟩
  let L := support P (.inl p)
  let f := number L
  let g := readState L (.inl p)
  let T := Reindex.indexed S bd f
  let A := Joint.engine D d le T (Reindex.binary S bd f bin)
  let i := f (.inl p)
  refine ⟨(A.form i).body,(A.form i).dim,fun x => (A.spec i x).trans ?_⟩
  rw [iffReach]
  constructor
  · intro h
    have rev : Reindex.Compatible (Rows.system T) (labelledSystem S) g := by
      intro a ha
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
      obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu
      refine List.mem_map.mpr ⟨r.val,r.property,?_⟩
      exact Prod.ext (recover P (.inl p) r.val.transition
        (List.mem_map.mpr ⟨r.val,r.property,rfl⟩)).symm rfl
    have b := Reindex.map_reach g rev h
    have e : g i = .inl p := read_num _ (show Sum.inl p ∈ L from List.mem_cons_self)
    rw [e,iffReach] at b
    exact backward b
  · intro h
    refine Reindex.map_reach f (S := labelledSystem S) ?_ ((iffReach ..).mpr (forward h))
    intro a ha
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨⟨u,hu⟩,List.mem_attach ..,rfl⟩,rfl⟩

end AckermannBVASS.LabelSplit
