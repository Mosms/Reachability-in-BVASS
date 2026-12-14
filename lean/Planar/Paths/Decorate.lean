import Planar.Paths.IntegerLoops

namespace Planar.Paths.Decorate
open Plane Contraction CycleBasis IntegerBase IntegerLoops

variable {G : Plane.Graph (Fin N)}

/-- Stars may be placed at different visited bases on the fixed path. -/
inductive Raw (G : Plane.Graph (Fin N)) : Fin N → Fin N → Type where
  | nil (p : Fin N) : Raw G p p
  | edge {p r q} (a : Vec) : G p a r → Raw G r q → Raw G p q
  | star {p q} (t : Path G p p) (k : Nat) : Raw G p q → Raw G p q

def Raw.spine : Raw G p q → Path G p q
  | .nil _ => .nil _
  | .edge a e t => .cons a e t.spine
  | .star _ _ t => t.spine

def Raw.stars : Raw G p q → List (Loop G × Nat)
  | .nil _ => []
  | .edge _ _ t => t.stars
  | .star c k t => (⟨_,c⟩,k)::t.stars

def Raw.plain : Path G p q → Raw G p q
  | .nil p => .nil p
  | .cons a e t => .edge a e (Raw.plain t)

theorem Raw.plain_spec (t : Path G p q) : (Raw.plain t).spine=t ∧ (Raw.plain t).stars=[] := by
  induction t with
  | nil => exact ⟨rfl,rfl⟩
  | cons a e t ih => simp [plain,spine,stars,ih]

theorem inject_star (r : Raw G p q) (c : Loop G) (k : Nat) (atC : visits r.spine c.base) :
    ∃ s : Raw G p q, s.spine=r.spine ∧ s.stars.Perm ((c,k)::r.stars) := by
  obtain ⟨z,loop⟩ := c
  induction r with
  | nil p =>
    have e : z=p := by simpa [Raw.spine,visits,Path.sources] using atC
    subst z; exact ⟨.star loop k (.nil _),rfl,.refl _⟩
  | @edge p a q d e r ih =>
    by_cases same : p=z
    · subst z; exact ⟨.star loop k (.edge d e r),rfl,.refl _⟩
    · have h : visits r.spine z := by simpa [Raw.spine,visits,Path.sources,Ne.symm same] using atC
      obtain ⟨s,sp,sc⟩ := ih h
      exact ⟨.edge d e s,by simp [Raw.spine,sp],sc⟩
  | @star p q t j r ih =>
    obtain ⟨s,sp,sc⟩ := ih atC
    exact ⟨.star t j s,sp,(sc.cons _).trans (.swap ..)⟩

theorem decorate (t : Path G p q) (cs : List (Loop G × Nat)) (atBases : ∀ e∈cs,visits t e.1.base) :
    ∃ s : Raw G p q, s.spine=t ∧ s.stars.Perm cs := by
  induction cs with
  | nil => exact ⟨.plain t,(Raw.plain_spec t).1,(Raw.plain_spec t).2 ▸ .nil⟩
  | cons c cs ih =>
    obtain ⟨s,sp,sc⟩ := ih (fun e he => atBases e (by simp [he]))
    obtain ⟨v,vs,vc⟩ := inject_star s c.1 c.2 (sp ▸ atBases c (by simp))
    exact ⟨v,vs.trans sp,vc.trans (sc.cons _)⟩

def Raw.blocks (f : Vec → Int) : Raw G p q → List Block
  | .nil _ => []
  | .edge a _ t => .fixed [f a] :: t.blocks f
  | .star c k t => .star (c.word.map f) k :: t.blocks f

theorem written_length (r : Raw G p q) (f : Vec→Int) :
    (written (r.blocks f)).length=r.spine.word.length+starLength r.stars := by
  induction r with
  | nil => rfl
  | edge a e r ih =>
    simp only [Raw.blocks,written,List.flatMap_cons,Block.body,List.singleton_append,
      List.length_cons,Raw.spine,Path.word,Raw.stars] at *
    omega
  | star c k r ih =>
    change ((c.word.map f)++written (r.blocks f)).length = r.spine.word.length+
      (c.word.length+starLength r.stars)
    rw [List.length_append,List.length_map,ih]; omega

theorem expanded_effect (r : Raw G p q) (f : Vec→Int) :
    (expand (r.blocks f)).sum=coord f r.spine.word+insertionCost f r.stars := by
  induction r with
  | nil => rfl
  | edge a e r ih =>
    change f a + (expand (r.blocks f)).sum=(f a+coord f r.spine.word)+insertionCost f r.stars
    rw [ih]; omega
  | star c k r ih =>
    change (copies (c.word.map f) k ++ expand (r.blocks f)).sum =
      coord f r.spine.word+((k:Int)*coord f c.word+insertionCost f r.stars)
    rw [List.sum_append,sum_copies,ih]; unfold coord; omega

theorem written_bounded (r : Raw G p q) (f : Vec→Int) (W : Nat)
    (h : ∀ p a q, G p a q → (f a).natAbs≤W) :
    ∀ z∈written (r.blocks f), z.natAbs≤W := by
  have members {p q} (t : Path G p q) : ∀ z∈t.word, (f z).natAbs≤W := by
    induction t with
    | nil => simp [Path.word]
    | cons a e t ih => intro z hz; rcases List.mem_cons.mp hz with rfl|v; exact h _ _ _ e; exact ih _ v
  induction r with
  | nil => simp [Raw.blocks,written]
  | edge a e r ih =>
    intro z hz; rcases List.mem_cons.mp hz with rfl|z'; exact h _ _ _ e; exact ih _ z'
  | star c k r ih =>
    intro z hz; rcases List.mem_append.mp hz with m|m
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m; exact members c _ ha
    · exact ih z m

theorem signs (r : Raw G p q) (f : Vec→Int) (b : Bool)
    (ok : ∀ e∈r.stars,0≤Cone.signed b (coord f e.1.path.word)) :
    ∀ k∈r.blocks f, if b then k.up else k.down := by
  induction r with
  | nil => simp [Raw.blocks]
  | edge a e r ih =>
    intro k hk; rcases List.mem_cons.mp hk with rfl|m
    · cases b <;> trivial
    · exact ih ok k m
  | star c n r ih =>
    intro k hk; rcases List.mem_cons.mp hk with rfl|m
    · have h := ok (⟨_,c⟩,n) (by simp [Raw.stars])
      cases b <;> simp [Block.up,Block.down,Cone.signed,coord] at * <;> omega
    · exact ih (fun e he => ok e (List.mem_cons_of_mem _ he)) k m

theorem executes_of (u : Vec) (w : List Vec) (hx : Legal u.1 (w.map Prod.fst))
    (hy : Legal u.2 (w.map Prod.snd)) : Executes u w (add u (effect w)) := by
  induction w generalizing u with
  | nil => simpa [effect,coord,add] using Executes.nil (u:=u) ⟨hx,hy⟩
  | cons a t ih =>
    have tail := ih (add u a) hx.2 hy.2
    apply Executes.cons ⟨hx.1,hy.1⟩
    simpa [effect,coord,add,Int.add_assoc] using tail

theorem repeats_map (f : Vec→Int) (t : List Vec) (n : Nat) :
    (Repeats t n).map f = copies (t.map f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Repeats,copies,ih]

theorem realize (r : Raw G p q) (u : Vec)
    (hx : Legal u.1 (expand (r.blocks Prod.fst))) (hy : Legal u.2 (expand (r.blocks Prod.snd))) :
    Plane.Scheme G (p,u) (q,(u.1+(expand (r.blocks Prod.fst)).sum,u.2+(expand (r.blocks Prod.snd)).sum))
      r.stars.length (r.spine.word.length+starLength r.stars) (r.spine.word.length+insertionLength r.stars) := by
  have legal_start {z : Int} {w : Word} (ok : Legal z w) : 0≤z := by cases w <;> first | exact ok | exact ok.1
  induction r generalizing u with
  | nil =>
    simpa [Raw.spine,Raw.stars,Raw.blocks,starLength,insertionLength,expand,Path.word] using
      (Plane.Scheme.fixed (G:=G) (.nil _) (.nil (u:=u) ⟨hx,hy⟩))
  | @edge p r q a e s ih =>
    have tail := ih (add u a) hx.2 hy.2
    let single : Path G p r := .cons a e (.nil _)
    have head : Plane.Scheme G (p,u) (r,add u a) 0 1 1 :=
      .fixed single (.cons ⟨hx.1,hy.1⟩ (.nil ⟨legal_start hx.2,legal_start hy.2⟩))
    simpa [Raw.spine,Raw.stars,Raw.blocks,Path.word,expand,Block.expand,add,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Int.add_assoc] using head.append tail
  | @star p q c n s ih =>
    have x := (legal_append _ _ _).mp hx
    have y := (legal_append _ _ _).mp hy
    let u' := add u (effect (Repeats c.word n))
    have ex : u'.1=u.1+(copies (c.word.map Prod.fst) n).sum := by simp [u',add,effect,coord,repeats_map]
    have ey : u'.2=u.2+(copies (c.word.map Prod.snd) n).sum := by simp [u',add,effect,coord,repeats_map]
    have head : Plane.Scheme G (p,u) (p,u') 1 c.word.length (n*c.word.length) :=
      .star c n (executes_of u _ (by rw [repeats_map]; exact x.1) (by rw [repeats_map]; exact y.1))
    have tail := ih u' (ex ▸ x.2) (ey ▸ y.2)
    simpa [Raw.spine,Raw.stars,Raw.blocks,expand,Block.expand,starLength,insertionLength,ex,ey,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Int.add_assoc] using head.append tail

end Planar.Paths.Decorate
