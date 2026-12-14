import Query

namespace AckermannBVASS.Arity

inductive Derives (S : PlainSystem Q d) : Q → Vec d → Prop where
  | node (r : Transition Q d) (ys : List (Q × Vec d)) (hr : r ∈ S.rules)
      (states : ys.map Prod.fst = r.children)
      (children : ∀ y ∈ ys, Derives S y.1 y.2)
      (eq : equation r.update (zero d) (ys.map Prod.snd) x) : Derives S r.target x

theorem collect {S : System Q d} (ys : List (Q × Vec d))
    (ok : ∀ y ∈ ys, Reach S y.1 y.2) :
    ∃ ts : List (Tree d Q), ts.map Tree.root = ys ∧ ∀ t ∈ ts, t.Valid S := by
  induction ys with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons y ys ih =>
    obtain ⟨t,ht,vt⟩ := ok y (by simp)
    obtain ⟨ts,h,e⟩ := ih (fun z hz => ok z (by simp [hz]))
    refine ⟨t::ts,by simp [ht,h],fun u hu => ?_⟩
    rcases List.mem_cons.mp hu with rfl | mem
    · exact vt
    · exact e u mem

theorem plain {S : System Q d} {P : PlainSystem Q d}
    (rules : ∀ r v, (∃ X, (r,X) ∈ S.rules ∧ X v) ↔ r ∈ P.rules ∧ v = zero d)
    (p : Q) (x : Vec d) : Reach S p x ↔ Derives P p x := by
  constructor
  · apply reach_covered
    intro r v z ts hv ih
    rw [Tree.Valid] at hv
    obtain ⟨hr,cs,eq,_⟩ := hv
    obtain ⟨mem,rfl⟩ := (rules r v).mp hr
    refine .node r (ts.map Tree.root) mem (by simpa [Function.comp_def] using cs) ?_
      (by simpa [Function.comp_def] using eq)
    intro y hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hy
    exact ih t ht
  · intro t
    induction t with
    | node r ys hr states _ eq ih =>
      obtain ⟨ts,rfl,all⟩ := collect ys ih
      simp only [List.map_map,Function.comp_def] at states eq
      exact ⟨.node r (zero d) _ ts,rfl,Tree.valid_node
        ((rules ..).mpr ⟨hr,rfl⟩) states eq all⟩

theorem plain_iff (S : PlainSystem Q d) (p : Q) (x : Vec d) :
    Reach S.labelled p x ↔ Derives S p x := by
  apply plain
  intro r v
  constructor
  · rintro ⟨X,mem,ok⟩
    obtain ⟨t,h,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact ⟨h,ok⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨r,h,rfl⟩,rfl⟩

@[simp] def tails : List Q → List (List Q)
  | [] => [[]]
  | p::ps => (p::ps)::tails ps

abbrev State (Q : Type) := Sum Q (List Q)

def aux (d : Nat) : List Q → Transition (State Q) d
  | [] => ⟨[],fun _ => 0,.inr []⟩
  | p::ps => ⟨[.inl p,.inr ps],fun _ => 0,.inr (p::ps)⟩

def top (r : Transition Q d) : Transition (State Q) d :=
  ⟨[.inr r.children],r.update,.inl r.target⟩

def splitRules (S : PlainSystem Q d) : PlainSystem (State Q) d :=
  ⟨S.rules.flatMap fun r => top r :: (tails r.children).map (aux d)⟩

theorem split_mem (S : PlainSystem Q d) (a : Transition (State Q) d) :
    a ∈ (splitRules S).rules ↔
    ∃ r ∈ S.rules, a = top r ∨ ∃ ps ∈ (tails r.children), aux d ps = a := by
  simp [splitRules]

theorem binary (S : PlainSystem Q d) (a : Transition (State Q) d)
    (mem : a ∈ (splitRules S).rules) : a.children.length ≤ 2 := by
  obtain ⟨r,_,rfl | ⟨ps,_,rfl⟩⟩ := (split_mem ..).mp mem
  · simp [top]
  · cases ps <;> simp [aux]

theorem forest {S : PlainSystem Q d} (ys : List (Q × Vec d))
    (avail : ∀ ps ∈ tails (ys.map Prod.fst), aux d ps ∈ (splitRules S).rules)
    (ok : ∀ y ∈ ys, Derives (splitRules S) (.inl y.1) y.2) :
    Derives (splitRules S) (.inr (ys.map Prod.fst)) (sumList (ys.map Prod.snd)) := by
  induction ys with
  | nil =>
    exact .node (aux d []) [] (avail [] (by simp)) rfl (by simp)
      (fun j => by simp [aux,zero,sumList])
  | cons y ys ih =>
    have recu := ih (fun ps hp => avail ps (by simp [hp])) (fun z hz => ok z (by simp [hz]))
    refine .node (aux d (y.1::ys.map Prod.fst))
      [(.inl y.1,y.2),(.inr (ys.map Prod.fst),sumList (ys.map Prod.snd))]
      (avail _ (by simp)) rfl ?_ (fun j => by simp [aux,zero,sumList])
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro z (rfl | rfl)
    · exact ok y (by simp)
    · exact recu

theorem forward {S : PlainSystem Q d} (h : Derives S p x) :
    Derives (splitRules S) (.inl p) x := by
  induction h with
  | node r ys hr cs _ eq ih =>
    refine .node (top r) [(.inr r.children,sumList (ys.map Prod.snd))]
      ((split_mem ..).mpr ⟨r,hr,.inl rfl⟩) rfl ?_ (fun j => by simpa [top,sumList] using eq j)
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    rw [← cs]
    exact forest ys (fun ps hp => (split_mem ..).mpr
      ⟨r,hr,.inr ⟨ps,by rwa [← cs],rfl⟩⟩) ih

def Meaning (S : PlainSystem Q d) : State Q → Vec d → Prop
  | .inl p,x => Derives S p x
  | .inr ps,x => ∃ ys : List (Q × Vec d), ys.map Prod.fst = ps ∧
      (∀ y ∈ ys, Derives S y.1 y.2) ∧ x = sumList (ys.map Prod.snd)

theorem backward {S : PlainSystem Q d} (h : Derives (splitRules S) p x) :
    Meaning S p x := by
  induction h with
  | @node x a ys mem cs _ eq ih =>
    obtain ⟨r,hr,rfl | ⟨ps,_,rfl⟩⟩ := (split_mem ..).mp mem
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
          exact Derives.node r ts hr states ok (fun j => by simpa [top,sumList] using eq j)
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

theorem equivalent (S : PlainSystem Q d) (p : Q) (x : Vec d) :
    Derives (splitRules S) (.inl p) x ↔ Reach S.labelled p x := by
  rw [plain_iff]
  exact ⟨fun h => backward h,forward⟩

end AckermannBVASS.Arity
