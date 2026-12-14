import Arity

namespace AckermannBVASS.Arity

def support (S : PlainSystem Q d) (p : Q) :=
  p :: S.rules.flatMap fun r => r.target :: r.children

variable [DecidableEq Q]

def number (L : List Q) (p : Q) : Fin (L.length+1) :=
  ⟨L.idxOf p,Nat.lt_succ_of_le List.idxOf_le_length⟩

def readState (L : List Q) (p : Q) (i : Fin (L.length+1)) :=
  if h : i.val < L.length then L[i.val] else p

theorem read_num {L : List Q} (p : Q) (mem : u ∈ L) :
    readState L p (number L u) = u := by
  simp only [readState,number,dite_eq_left (List.idxOf_lt_length_iff.mpr mem),List.getElem_idxOf]

def rename (f : Q → R) (r : Transition Q d) : Transition R d :=
  ⟨r.children.map f,r.update,f r.target⟩

omit [DecidableEq Q] in
theorem transport {S : PlainSystem Q d} {T : PlainSystem R d} (f : Q → R)
    (rules : ∀ r ∈ S.rules, rename f r ∈ T.rules) (h : Derives S p x) :
    Derives T (f p) x := by
  induction h with
  | node r ys hr cs _ eq ih =>
    refine .node (rename f r) (ys.map fun y => (f y.1,y.2)) (rules r hr) ?_ ?_ ?_
    · simp [rename,← cs,Function.comp_def]
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
      exact ih y hy
    · simpa [rename,Function.comp_def] using eq

def numbered (S : PlainSystem Q d) (p : Q) : PlainSystem (Fin ((support S p).length+1)) d :=
  ⟨S.rules.map (rename (number (support S p)))⟩

theorem recover (S : PlainSystem Q d) (p : Q) (r : Transition Q d) (mem : r ∈ S.rules) :
    rename (readState (support S p) p) (rename (number (support S p)) r) = r := by
  have inside (u : Q) (h : u ∈ r.target :: r.children) : u ∈ support S p :=
    List.mem_cons_of_mem p (List.mem_flatMap.mpr ⟨r,mem,h⟩)
  have cs : (r.children.map (number (support S p))).map (readState (support S p) p) =
      r.children := by
    rw [List.map_map]
    exact List.map_congr_left (g := id) (fun u h =>
      read_num p (inside u (List.mem_cons_of_mem _ h))) |>.trans (List.map_id _)
  simp only [rename,cs,read_num p (inside _ List.mem_cons_self)]

theorem numbered_iff (S : PlainSystem Q d) (p : Q) (x : Vec d) :
    Derives (numbered S p) (number (support S p) p) x ↔ Derives S p x := by
  constructor
  · intro h
    have back : ∀ r ∈ (numbered S p).rules, rename (readState (support S p) p) r ∈ S.rules := by
      intro r hr
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
      rwa [recover S p t ht]
    have t := transport _ back h
    rwa [read_num p (show p ∈ support S p from List.mem_cons_self)] at t
  · exact transport _ (fun r hr => List.mem_map.mpr ⟨r,hr,rfl⟩)

def asTable (D : Nat) (S : PlainSystem (Fin q) d) : Rows.Table D d q :=
  S.rules.map fun r => (r,Rows.point D (zero d))

theorem table_iff (D : Nat) (S : PlainSystem (Fin q) d) (p : Fin q) (x : Vec d) :
    Reach (Rows.system (asTable D S)) p x ↔ Derives S p x := by
  apply plain
  intro r v
  constructor
  · rintro ⟨X,mem,ok⟩
    obtain ⟨t,ht,h⟩ := List.mem_map.mp mem
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    exact ⟨ha,(Rows.point_spec ..).mp ok⟩
  · rintro ⟨h,rfl⟩
    exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨r,h,rfl⟩,rfl⟩,(Rows.point_spec ..).mpr rfl⟩

def prepare (D : Nat) (S : PlainSystem Q d) (p : Q) :=
  asTable D (numbered (splitRules S) (.inl p))

theorem prepare_binary (D : Nat) (S : PlainSystem Q d) (p : Q) :
    Rank.Binary (Rows.system (prepare D S p)) := by
  intro r h
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hu
  simpa [rename] using binary S v hv

theorem prepare_iff (D : Nat) (S : PlainSystem Q d) (p : Q) (x : Vec d) :
    Reach (Rows.system (prepare D S p))
      (number (support (splitRules S) (.inl p)) (.inl p)) x ↔ Reach S.labelled p x := by
  rw [prepare,table_iff,numbered_iff,equivalent]

end AckermannBVASS.Arity
