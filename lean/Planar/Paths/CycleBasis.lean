import Planar.Paths.Plane

namespace Planar.Paths.CycleBasis

open Contraction Plane

variable {N : Nat} {G : Plane.Graph (Fin N)}

def visits {R : X → E → X → Prop} (t : Path R p q) (x : X) := x∈t.sources ∨ x=q

theorem sources_append {R : X → E → X → Prop} (t : Path R p q) (s : Path R q r) :
    (t.append s).sources=t.sources++s.sources := by induction t <;> simp_all [Path.append,Path.sources]

theorem starts {R : X → E → X → Prop} (t : Path R p q) : visits t p := by
  cases t <;> simp [visits,Path.sources]

theorem joined {R : X → E → X → Prop} (t : Path R p q) (s : Path R q r) :
    visits (t.append s) z ↔ visits t z ∨ visits s z := by
  have := starts s
  simp only [visits,sources_append,List.mem_append] at *
  grind

theorem cut {R : X → E → X → Prop} (t : Path R p q) (v : X) (h : visits t v) :
    ∃ (l : Path R p v) (r : Path R v q),
      t.word=l.word++r.word ∧ t.sources=l.sources++r.sources := by
  induction t with
  | nil p =>
    have : v=p := by simpa [visits,Path.sources] using h
    subst v; exact ⟨.nil _,.nil _,rfl,rfl⟩
  | @cons p a q e edge tail ih =>
    by_cases eq : p=v
    · subst v; exact ⟨.nil _,.cons e edge tail,rfl,rfl⟩
    · have has : visits tail v := by simp_all [visits,Path.sources] <;> grind
      obtain ⟨l,r,w,src⟩ := ih has
      exact ⟨.cons e edge l,r,congrArg (e::·) w,congrArg (p::·) src⟩

def coord (f : Plane.Vec→Int) (t : List Plane.Vec) := (t.map f).sum

@[simp] theorem coord_append (f : Plane.Vec→Int) (u v : List Plane.Vec) :
    coord f (u++v)=coord f u+coord f v := by simp [coord]

structure Loop (G : Plane.Graph (Fin N)) where
  base : Fin N
  path : Path G base base

def cost (f : Plane.Vec→Int) (ls : List (Loop G)) := (ls.map (fun c => coord f c.path.word)).sum

private theorem cost_append (f : Plane.Vec→Int) (l r : List (Loop G)) :
    cost f (l++r)=cost f l+cost f r := by simp [cost]

structure Removal (t : Path G p q) where
  spine : Path G p q
  cycles : List (Loop G)
  short : ∀ c∈cycles, c.path.word.length≤N
  original : ∀ c∈cycles, visits t c.base
  balance : ∀ f, coord f t.word = coord f spine.word+cost f cycles

private theorem proper : ∀ {x y : Fin N} (w : Path G x y) (p : Fin N), p∈w.sources →
  ∃ (u : Path G x p) (v : Path G p y), w.word=u.word++v.word ∧
    w.sources=u.sources++v.sources ∧ 0<v.sources.length := by
  intro x y w
  induction w with
  | nil => simp [Path.sources]
  | @cons x z y a h w ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hm
    · exact ⟨.nil _,.cons a h w,rfl,rfl,by simp [Path.sources]⟩
    · obtain ⟨u,v,e,s,k⟩ := ih _ hm
      exact ⟨.cons a h u,v,congrArg (a::·) e,congrArg (x::·) s,k⟩

private theorem reduce (t : Path G p q) :
    ∃ b : Removal t, b.spine.sources.Nodup ∧ b.spine.sources.Sublist t.sources := by
  induction t with
  | nil p =>
    exact ⟨⟨.nil _,[],by simp,by simp,by simp [coord,cost,Path.word]⟩,by simp [Path.sources],.refl _⟩
  | @cons p a q e edge tail ih =>
    obtain ⟨b,nd,sub⟩ := ih
    have prev (c) (mem : c∈b.cycles) : visits (.cons e edge tail) c.base := by
      have v:=b.original c mem
      simp_all [visits,Path.sources] <;> grind
    by_cases hp : p∈b.spine.sources
    · obtain ⟨l,r,words,parts,nonempty⟩ := proper b.spine p hp
      suffices smaller : l.word.length<N by
        let loop : Loop G := ⟨p,.cons e edge l⟩
        have bound : loop.path.word.length≤N := by simp [loop,Path.word]; omega
        refine ⟨⟨r,loop::b.cycles,?_,?_,?_⟩,?_,?_⟩
        · intro c hc; rcases List.mem_cons.mp hc with rfl|m; exact bound; exact b.short c m
        · intro c hc; rcases List.mem_cons.mp hc with rfl|m; exact starts _; exact prev c m
        · intro f
          have bal := b.balance f
          rw [words,coord_append] at bal
          simp [loop,cost,coord,Path.word] at bal ⊢
          omega
        · rw [parts] at nd
          exact nd.sublist (List.sublist_append_right ..)
        · refine ((List.sublist_append_right l.sources r.sources).trans ?_).cons _
          simpa only [←parts] using sub
      have card := nd.length_le_of_subset (l₂:=List.finRange N) (fun x _ => List.mem_finRange x)
      rw [List.length_finRange,parts,List.length_append, l.length_eq] at card
      omega
    · refine ⟨⟨.cons e edge b.spine,b.cycles,b.short,prev,?_⟩,?_,?_⟩
      · intro f
        have h := b.balance f
        simp [coord,Path.word] at *; omega
      · exact List.nodup_cons.mpr ⟨hp,nd⟩
      · exact sub.cons_cons _

private theorem partition_size {α : Type} {P : α→Prop} [DecidablePred P] (xs : List α) :
    (xs.filter (fun x => decide (P x))).length+(xs.filter (fun x => !(decide (P x)))).length=xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih => by_cases h : P a <;> simp [h] at * <;> omega

private theorem marked (marks : List (Fin N)) (t : Path G p q) : ∃ b : Removal t,
    b.spine.word.length ≤ N*(marks.length+1) ∧ ∀ x∈marks, visits t x → visits b.spine x := by
  classical
  cases marks with
  | nil =>
    obtain ⟨b,nd,_⟩ := reduce t
    have h:=nd.length_le_of_subset (l₂:=List.finRange N) (fun x _ => List.mem_finRange x)
    exact ⟨b,by simpa [b.spine.length_eq] using h,by simp⟩
  | cons v vs =>
    by_cases there : visits t v
    · obtain ⟨l,r,words,parts⟩ := cut t v there
      let L:=vs.filter (fun x => decide (visits l x))
      let R:=vs.filter (fun x => !decide (visits l x))
      have count : L.length+R.length=vs.length := partition_size vs
      obtain ⟨left,hl,keepL⟩ := marked L l
      obtain ⟨right,hr,keepR⟩ := marked R r
      have whole (x) : visits t x ↔ visits l x ∨ visits r x := by
        rw [← joined l r]
        simp [visits,parts,sources_append]
      refine ⟨⟨left.spine.append right.spine,left.cycles++right.cycles,?_,?_,?_⟩,?_,?_⟩
      · intro c hc
        rcases List.mem_append.mp hc with h|h
        · exact left.short c h
        · exact right.short c h
      · intro c hc
        rcases List.mem_append.mp hc with h|h
        · exact (whole c.base).mpr (.inl (left.original c h))
        · exact (whole c.base).mpr (.inr (right.original c h))
      · intro f
        rw [words,Path.word_append,coord_append,coord_append,cost_append,left.balance f,right.balance f]
        omega
      · simp only [Path.word_append,List.length_append,List.length_cons]
        have e : N*(List.length L+1)+N*(List.length R+1)=N*(vs.length+1+1) := by
          rw [← Nat.mul_add]; congr 1; omega
        omega
      · intro x mx orig
        apply (joined ..).mpr
        rcases List.mem_cons.mp mx with rfl|m
        · exact .inr (starts _)
        · by_cases a : visits l x
          · exact .inl (keepL _ (by simp [L,m,a]) a)
          · exact .inr (keepR _ (by simp [R,m,a]) ((whole _).mp orig |>.resolve_left a))
    · obtain ⟨b,bd,preserve⟩ := marked vs t
      refine ⟨b,Nat.le_trans bd (Nat.mul_le_mul_left _ (by simp)),?_⟩
      intro x mem hx
      rcases List.mem_cons.mp mem with rfl|z
      · contradiction
      · exact preserve x z hx
termination_by marks.length
decreasing_by all_goals simp_wf <;> first | apply Nat.lt_succ_of_le; exact List.length_filter_le .. | omega

/-- A short genuine control word retains a visit to every removed cycle base.
The sum identities hold for either coordinate or for any additive edge labelling. -/
theorem basis (t : Path G p q) : ∃ b : Removal t,
    b.spine.word.length≤N*(N+1) ∧ ∀ c∈b.cycles, visits b.spine c.base := by
  obtain ⟨b,n,keep⟩:=marked (List.finRange N) t
  exact ⟨b,by simpa using n,fun c hc => keep _ (by simp) (b.original _ hc)⟩

private theorem repeat_cost (t : Path G p p) (n : Nat) (f : Plane.Vec→Int) :
    coord f (repeatTrail t n).word=(n:Int)*coord f t.word := by
  induction n with
  | zero => simp [repeatTrail,Path.word,coord]
  | succ n ih => simp [repeatTrail,Path.word_append,ih,Int.add_mul,Int.add_comm]

/-- Insert any chosen multiplicity at a retained base, preserving all old visits. -/
theorem insert (t : Path G p q) (c : Loop G) (n : Nat) (atBase : visits t c.base) :
    ∃ s : Path G p q, s.word.length=t.word.length+n*c.path.word.length ∧
      (∀ f,coord f s.word=coord f t.word+(n:Int)*coord f c.path.word) ∧
      ∀ z,visits t z → visits s z := by
  obtain ⟨l,r,w,parts⟩:=cut t c.base atBase
  let m := repeatTrail c.path n
  refine ⟨(l.append m).append r,?_,?_,?_⟩
  · have h : m.word.length=n*c.path.word.length := by simp [m,repeat_word,repeats_length]
    simp [Path.word_append,w,h]; omega
  · intro f
    have h : coord f m.word=(n:Int)*coord f c.path.word := repeat_cost .. 
    rw [Path.word_append,Path.word_append,w,coord_append,coord_append,coord_append,h]
    omega
  · intro x old
    rw [joined,joined]
    rcases old with mem|last
    · rw [parts] at mem
      rcases List.mem_append.mp mem with a|b
      · exact .inl (.inl (.inl a))
      · exact .inr (.inl b)
    · exact .inr (.inr last)

def insertionLength (cs : List (Loop G × Nat)) :=
  (cs.map (fun (c,k) => k*c.path.word.length)).sum
def insertionCost (f : Plane.Vec→Int) (cs : List (Loop G × Nat)) :=
  (cs.map (fun (c,k) => (k:Int)*coord f c.path.word)).sum

theorem insert_all (t : Path G p q) (cs : List (Loop G × Nat))
    (available : ∀ c∈cs, visits t c.1.base) :
    ∃ s : Path G p q, s.word.length=t.word.length+insertionLength cs ∧
      (∀ f,coord f s.word=coord f t.word+insertionCost f cs) ∧
      ∀ z,visits t z → visits s z := by
  induction cs generalizing t with
  | nil => exact ⟨t,by simp [insertionLength],by simp [insertionCost],fun _ a => a⟩
  | cons c cs ih =>
    obtain ⟨a,al,ac,kept⟩ := insert t c.1 c.2 (available c (by simp))
    obtain ⟨b,bl,bc,kept'⟩ := ih a (fun v m => kept _ (available _ (by simp [m])))
    refine ⟨b,?_,?_,fun z h => kept' _ (kept z h)⟩
    · rw [bl,al]; simp [insertionLength,Nat.add_assoc]
    · intro f; rw [bc f,ac f]; simp [insertionCost,Int.add_assoc]

end Planar.Paths.CycleBasis
