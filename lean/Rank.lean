import AckermannBVASS.Contexts
import AckermannBVASS.PathFormula

namespace AckermannBVASS.Rank

structure Grammar (Q : Type) (d : Nat) where
  base : Q → Vec d → Prop
  unary : Q → Q → Effect d → Prop
  pair : Q → Q → Q → Effect d → Prop

variable {G : Grammar Q d}

/-- An upper bound on relative Strahler number. The orientation of the
    two children designates the child on the spine. -/
inductive AtMost (G : Grammar Q d) : Nat → Q → Vec d → Prop
  | start : G.base p x → AtMost G 0 p x
  | up : AtMost G h p x → AtMost G (h+1) p x
  | one : G.unary p r a → AtMost G h p x →
      (∀ j, (z j : Int) = (x j : Int) + a j) → AtMost G h r z
  | two : (G.pair p q r a ∨ G.pair q p r a) →
      AtMost G (h+1) p x → AtMost G h q y →
      (∀ j, (z j : Int) = (x j : Int) + y j + a j) → AtMost G (h+1) r z

theorem AtMost.weaken (t : AtMost G h p x) (le : h ≤ k) : AtMost G k p x := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  induction n with
  | zero => exact t
  | succ n ih => exact .up (ih (by omega))

def aggregate (b : Vec d) (ys : List (Vec d)) :=
  add b (sumList (ys.map fun y => subtract y b))

structure Colour {Q : Type} {d : Nat} {G : Grammar Q d} where
  state : Q
  base : Vec d
  modulus : Nat
  large : 2 ≤ modulus
  valid : AtMost G 0 state base
  member : Vec d → Prop
  dominates : ∀ y, member y → AckermannBVASS.dominates y base
  batch : ∀ h (ys : List (Vec d)), 1 ≤ h → ys.length = modulus →
    (∀ y ∈ ys, member y ∧ AtMost G h state y) →
    AtMost G h state (aggregate base ys)

abbrev Palette (G : Grammar Q d) (m : Nat) := Fin m → Colour (G := G)

def Covers (C : Palette G m) :=
  ∀ h q y, AtMost G h q y → ∃ i, (C i).state = q ∧ (C i).member y

def mass (xs : Fin m → List (Vec d)) :=
  ((List.finRange m).map fun i => (xs i).length).sum

def limit (C : Palette G m) :=
  ((List.finRange m).map fun i => (C i).modulus - 1).sum

def insertAt (xs : Fin m → List (Vec d)) (i : Fin m) (y : Vec d) :=
  fun j => if j = i then y :: xs j else xs j

theorem mass_insert (xs : Fin m → List (Vec d)) (i : Fin m) (y : Vec d) :
    mass (insertAt xs i y) = mass xs + 1 := by
  have aux (l : List (Fin m)) (nd : l.Nodup) :
      (l.map fun j => (insertAt xs i y j).length).sum =
      (l.map fun j => (xs j).length).sum + if i ∈ l then 1 else 0 := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have h := List.nodup_cons.mp nd
      rw [List.map_cons,List.sum_cons,ih h.2,List.map_cons,List.sum_cons]
      by_cases eq : j = i
      · subst j
        simp [insertAt,h.1]
        <;> omega
      · simp [insertAt,eq,Ne.symm eq]
        <;> omega
  simpa [mass] using aux (List.finRange m) (List.nodup_finRange m)

/-- A nonempty list records selected side subtrees of one colour.
    The aggregate plus any future excess can be used to transport that
    excess up to the root, at every rank above the recorded cuts. -/
structure Profile (C : Palette G m) (h : Nat) (p : Q) (x : Vec d) where
  xs : Fin m → List (Vec d)
  count : mass xs = h-1
  small : ∀ i, (xs i).length < (C i).modulus
  good : ∀ i y, y ∈ xs i → (C i).member y ∧ AtMost G h (C i).state y
  carry : ∀ i, xs i ≠ [] → ∀ k, h ≤ k → ∀ e,
    AtMost G k (C i).state (add (aggregate (C i).base (xs i)) e) →
    AtMost G k p (add x e)

theorem Profile.bound {C : Palette G m} (A : Profile C h p x) : h ≤ 1 + limit C := by
  have aux (l : List (Fin m)) : (l.map fun i => (A.xs i).length).sum ≤
      (l.map fun i => (C i).modulus-1).sum := by
    induction l with
    | nil => exact Nat.le_refl _
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      have := A.small i
      omega
  have hle : mass A.xs ≤ limit C := aux _
  rw [A.count] at hle
  omega

def blank (C : Palette G m) (p : Q) (x : Vec d) : Profile C 1 p x where
  xs := fun _ => []
  count := by
    unfold mass
    generalize List.finRange m = l
    induction l <;> simp_all
  small := fun i => by have := (C i).large; simp; omega
  good := by simp
  carry := by simp

def Profile.transport {C : Palette G m} (A : Profile C h p x)
    (lift : ∀ k, h ≤ k → ∀ e, AtMost G k p (add x e) → AtMost G k r (add z e)) :
    Profile C h r z :=
  ⟨A.xs,A.count,A.small,A.good,fun i ne k hk e t => lift k hk e (A.carry i ne k hk e t)⟩


theorem push_eq (b y e : Vec d) (ys : List (Vec d)) :
    add (aggregate b (y :: ys)) e = add (aggregate b ys) (add (subtract y b) e) := by
  funext j
  simp only [aggregate,List.map_cons,sumList_cons,add]
  omega

theorem only_eq {b y : Vec d} (hy : dominates y b) :
    aggregate b [y] = y := by
  funext j
  have := hy j
  simp [aggregate,sumList,add,subtract]
  omega

theorem extend {C : Palette G m} (A : Profile C h p x) (hh : 1 ≤ h)
    (i : Fin m) (edge : G.pair p (C i).state r a ∨ G.pair (C i).state p r a)
    (left : AtMost G h p x) (right : AtMost G h (C i).state y) (mem : (C i).member y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j)
    (minimal : ¬ AtMost G h r z) : Nonempty (Profile C (h+1) r z) := by
  have ok : ∀ u ∈ y :: A.xs i, (C i).member u ∧ AtMost G h (C i).state u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | ht
    · exact ⟨mem,right⟩
    · exact A.good i u ht
  have dom := (C i).dominates y mem
  have strict : (y :: A.xs i).length < (C i).modulus := by
    have le := A.small i
    apply Nat.lt_of_le_of_ne (by simp; omega)
    intro full
    have ne : A.xs i ≠ [] := by
      intro nil
      rw [nil] at full
      have := (C i).large
      simp at full
      omega
    have merged := (C i).batch h _ hh full ok
    have he : aggregate (C i).base (y :: A.xs i) =
        add (aggregate (C i).base (A.xs i)) (subtract y (C i).base) := by
      funext j
      simp only [aggregate,List.map_cons,sumList_cons,add]
      omega
    rw [he] at merged
    have high := A.carry i ne h (Nat.le_refl _) _ merged
    apply minimal
    cases h with
    | zero => omega
    | succ h =>
      refine .two edge high ((C i).valid.weaken (Nat.zero_le h)) (fun j => ?_)
      have := eq j
      have := dom j
      simp only [add,subtract]
      omega
  refine ⟨⟨insertAt A.xs i y,?_,?_,?_,?_⟩⟩
  · rw [mass_insert,A.count]; omega
  · intro j
    by_cases same : j = i
    · subst j; simpa [insertAt] using strict
    · simpa [insertAt,same] using A.small j
  · intro j u hu
    have hold : (C j).member u ∧ AtMost G h (C j).state u := by
      by_cases same : j = i
      · subst j; exact ok u (by simpa [insertAt] using hu)
      · exact A.good j u (by simpa [insertAt,same] using hu)
    exact ⟨hold.1,.up hold.2⟩
  · intro j ne k hk e t
    cases k with
    | zero => omega
    | succ k =>
      by_cases same : j = i
      · subst j
        simp only [insertAt,ite_true] at t
        by_cases nil : A.xs i = []
        · rw [nil,only_eq dom] at t
          refine .two edge.symm t (left.weaken (by omega)) (fun l => ?_)
          have := eq l
          simp only [add]
          omega
        · rw [push_eq] at t
          have main := A.carry i nil _ (by omega : h ≤ k+1) _ t
          refine .two edge main ((C i).valid.weaken (Nat.zero_le k)) (fun l => ?_)
          have := eq l
          have := dom l
          simp only [add,subtract]
          omega
      · simp only [insertAt,ite_eq_right same] at ne t
        have main := A.carry j ne _ (by omega : h ≤ k+1) _ t
        refine .two edge main (right.weaken (by omega)) (fun l => ?_)
        have := eq l
        simp only [add]
        omega


theorem profile_aux {C : Palette G m} (cover : Covers C) (t : AtMost G n r z)
    (pos : 1 ≤ n) (minimal : ¬ AtMost G (n-1) r z)
    (lower : ∀ h < n, 1 ≤ h → ∀ p x, AtMost G h p x →
      ¬ AtMost G (h-1) p x → Nonempty (Profile C h p x)) :
    Nonempty (Profile C n r z) := by
  classical
  induction t with
  | start => omega
  | up t => exact False.elim (minimal t)
  | @one p r a h x z edge child eq ih =>
    have minChild : ¬ AtMost G (h-1) p x := fun lo => minimal (.one edge lo eq)
    obtain ⟨A⟩ := ih pos minChild lower
    refine ⟨A.transport (fun k _ e u => .one edge u (fun j => ?_))⟩
    have := eq j
    simp only [add]
    omega
  | @two p q r a h x y z edge left right eq ih _ =>
    by_cases lo : AtMost G h p x
    · by_cases zero : h = 0
      · subst h; exact ⟨blank C r z⟩
      have minLeft : ¬ AtMost G (h-1) p x := by
        intro low
        apply minimal
        cases h with
        | zero => contradiction
        | succ h =>
          refine .two edge.symm right low (fun j => ?_)
          have := eq j
          omega
      obtain ⟨A⟩ := lower h (by omega) (by omega) p x lo minLeft
      obtain ⟨i,rfl,mem⟩ := cover h q y right
      exact extend A (by omega) i edge lo right mem eq minimal
    · obtain ⟨A⟩ := ih pos lo lower
      refine ⟨A.transport ?_⟩
      intro k hk e u
      cases k with
      | zero => omega
      | succ k =>
        refine .two edge u (right.weaken (by omega)) (fun j => ?_)
        have := eq j
        simp only [add]
        omega

theorem profile {C : Palette G m} (cover : Covers C) (t : AtMost G n p x)
    (pos : 1 ≤ n) (minimal : ¬ AtMost G (n-1) p x) : Nonempty (Profile C n p x) := by
  induction n using Nat.strongRecOn generalizing p x with
  | ind n ih =>
    exact profile_aux cover t pos minimal (fun h lt hpos _ _ u hu => ih h lt u hpos hu)

/-- Lemma 3.2, with one fewer slot per colour. -/
theorem compress {C : Palette G m} (cover : Covers C) (t : AtMost G n p x) :
    AtMost G (1 + limit C) p x := by
  classical
  induction n with
  | zero => exact t.weaken (by omega)
  | succ n ih =>
    by_cases lo : AtMost G n p x
    · exact ih lo
    obtain ⟨A⟩ := profile cover t (by omega) lo
    exact t.weaken A.bound


def rule (S : System Q d) (ps : List Q) (p : Q) (e : Effect d) :=
  ∃ a X v, (Transition.mk ps a p,X) ∈ S.rules ∧ X v ∧
    e = addEffect a (intVec v)

def grammar (S : System Q d) (Z : Q → Vec d → Prop) : Grammar Q d where
  base p x := Z p x ∨ ∃ e, rule S [] p e ∧ ∀ j, (x j : Int) = e j
  unary p r := rule S [p] r
  pair p q r := rule S [p,q] r

theorem applyRule {S : System Q d} {ps : List Q} {p : Q} {e : Effect d}
    (used : rule S ps p e) (ts : List (Tree d Q)) (states : ts.map (fun t => t.root.1) = ps)
    (valid : ∀ t ∈ ts, t.Valid S) {z : Vec d}
    (eq : ∀ j, (z j : Int) = e j + (sumList (ts.map (fun t => t.root.2)) j : Int)) :
    Reach S p z := by
  obtain ⟨a,X,v,mem,hv,rfl⟩ := used
  exact ⟨.node ⟨ps,a,p⟩ v z ts,rfl,Tree.valid_node ⟨X,mem,hv⟩ states eq valid⟩

theorem join {S : System Q d} {p q r : Q} {a : Effect d} {x y z : Vec d}
    (used : rule S [p,q] r a) (l : Reach S p x) (b : Reach S q y)
    (eq : ∀ j, (z j : Int) = (x j : Int) + y j + a j) : Reach S r z := by
  obtain ⟨t,rt,ht⟩ := l
  obtain ⟨u,ru,hu⟩ := b
  apply applyRule used [t,u] (by simp [rt,ru]) (by simp [ht,hu])
  intro j
  simp [rt,ru,sumList]
  have := eq j
  omega

theorem sound {S : System Q d} {Z : Q → Vec d → Prop}
    (zok : ∀ p x, Z p x → Reach S p x)
    (run : AtMost (grammar S Z) n p x) : Reach S p x := by
  induction run with
  | @start p x h =>
    rcases h with h|⟨e,used,eq⟩
    · exact zok p x h
    · exact applyRule used [] rfl (by simp) (by simp [sumList,eq])
  | up _ ih => exact ih
  | one used _ eq ih =>
    obtain ⟨t,rt,ht⟩ := ih
    apply applyRule used [t] (by simp [rt]) (by simp [ht])
    intro j
    simp [sumList,rt]
    have := eq j
    omega
  | two used _ _ eq hl hr =>
    rcases used with left|right
    · exact join left hl hr eq
    · exact join right hr hl (fun j => by have := eq j; omega)

def Binary (S : System Q d) := ∀ r ∈ S.rules, r.1.children.length ≤ 2

theorem bounded_rank {S : System Q d} (bin : Binary S) (Z : Q → Vec d → Prop)
    (run : Reach S p x) : ∃ k, AtMost (grammar S Z) k p x := by
  apply reach_covered (U := fun q y => ∃ k, AtMost (grammar S Z) k q y) _ run
  intro τ v y ts valid ih
  rw [Tree.Valid] at valid
  obtain ⟨⟨X,mem,hv⟩,states,eq,_⟩ := valid
  let e := addEffect τ.update (intVec v)
  have used : rule S (ts.map (fun t => t.root.1)) τ.target e := by
    rw [states]
    exact ⟨τ.update,X,v,mem,hv,rfl⟩
  have eff (j : Fin d) : (y j : Int) = e j + (sumList (ts.map (fun t => t.root.2)) j : Int) := eq j
  have len : ts.length ≤ 2 := by
    have h := congrArg List.length states
    rw [List.length_map] at h
    exact h.symm ▸ (bin _ mem)
  cases ts with
  | nil => exact ⟨0,.start (.inr ⟨e,used,by simpa [sumList] using eff⟩)⟩
  | cons t ts =>
    obtain ⟨k,l⟩ := ih t (by simp)
    cases ts with
    | nil =>
      refine ⟨k,.one used l (fun j => ?_)⟩
      have h := eff j
      simp [sumList] at h
      omega
    | cons u us =>
      obtain ⟨s,b⟩ := ih u (by simp)
      cases us with
      | cons => simp at len
      | nil =>
        refine ⟨max k s + 1,.two (.inl used) (l.weaken (by omega)) (b.weaken (by omega))
          (fun j => ?_)⟩
        have h := eff j
        simp [sumList] at h
        omega

theorem compression_iff {S : System Q d} {Z : Q → Vec d → Prop}
    (bin : Binary S) (zok : ∀ p x, Z p x → Reach S p x)
    {C : Palette (grammar S Z) m} (cover : Covers C) (p : Q) (x : Vec d) :
    Reach S p x ↔ AtMost (grammar S Z) (1 + limit C) p x := by
  constructor
  · intro run
    obtain ⟨_,t⟩ := bounded_rank bin Z run
    exact compress cover t
  · exact sound zok

end AckermannBVASS.Rank
