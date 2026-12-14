import Rank

namespace AckermannBVASS.Spine
open Rank

structure Network (Q : Type) (d m : Nat) where
  fixed : Q → Q → Effect d → Prop
  slot : Fin m → Q → Q → Effect d → Prop
  allowed : Fin m → Vec d → Prop
  member : Fin m → Vec d → Prop
  base : Fin m → Vec d
  modulus : Fin m → Nat
  large : ∀ i, 2 ≤ modulus i
  baseOK : ∀ i, allowed i (base i)
  lower : ∀ i y, member i y → dominates y (base i)
  cover : ∀ i p q a y, slot i p q a → allowed i y →
    ∃ j, slot j p q a ∧ allowed j y ∧ member j y
  merge : ∀ i ys, List.length ys = modulus i →
    (∀ y ∈ ys, allowed i y ∧ member i y) → allowed i (aggregate (base i) ys)

variable {N : Network Q d m}

def pay (x v : Vec d) (a : Effect d) (y : Vec d) :=
  ∀ j, (y j : Int) = (x j : Int) + v j + a j

inductive Run (N : Network Q d m) (p : Q) (x : Vec d) : Nat → Q → Vec d → Prop
  | nil : Run N p x 0 p x
  | edge : Run N p x k q y → N.fixed q r a →
      pay y (zero d) a z → Run N p x k r z
  | frozen : Run N p x k q y → N.slot i q r a →
      pay y (N.base i) a z → Run N p x k r z
  | free : Run N p x k q y → N.slot i q r a → N.allowed i v →
      pay y v a z → Run N p x (k+1) r z

theorem pay.shift {x v z : Vec d} (h : pay x v a z) (e : Vec d) :
    pay (add x e) v a (add z e) := by
  intro j
  have := h j
  simp only [add]
  omega

def Optimal (N : Network Q d m) (p : Q) (x : Vec d) (k : Nat) (q : Q) (z : Vec d) :=
  ∀ u, Run N p x u q z → k ≤ u

structure Record (N : Network Q d m) (p : Q) (x : Vec d) (k : Nat) (q : Q) (z : Vec d) where
  xs : Fin m → List (Vec d)
  count : mass xs = k
  small : ∀ i, (xs i).length < N.modulus i
  good : ∀ i v, v ∈ xs i → N.allowed i v ∧ N.member i v
  carry : ∀ i, xs i ≠ [] → ∀ e, N.allowed i (add (aggregate (N.base i) (xs i)) e) →
    ∃ u, Run N p x u q (add z e) ∧ u + (xs i).length ≤ k+1

def Record.advance (A : Record N p x k q y)
    (push : ∀ u e, Run N p x u q (add y e) → Run N p x u r (add z e)) :
    Record N p x k r z where
  xs := A.xs
  count := A.count
  small := A.small
  good := A.good
  carry i ne e ok := by
    obtain ⟨u,t,le⟩ := A.carry i ne e ok
    exact ⟨u,push u e t,le⟩

theorem Record.select (A : Record N p x k q y) (before : Run N p x k q y)
    (optimal : Optimal N p x (k+1) r z) (slot : N.slot i q r a) (ok : N.allowed i v)
    (mem : N.member i v) (h : pay y v a z) : Nonempty (Record N p x (k+1) r z) := by
  have good : ∀ u ∈ v::A.xs i, N.allowed i u ∧ N.member i u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact ⟨ok,mem⟩
    · exact A.good i u hu
  have dom := N.lower i v mem
  have restore (e : Vec d) : pay (add y (add (subtract v (N.base i)) e)) (N.base i) a (add z e) := by
    intro j
    have := dom j
    have := h j
    simp only [add,subtract]
    omega
  have strict : (v::A.xs i).length < N.modulus i := by
    apply Nat.lt_of_le_of_ne (by have := A.small i; simp; omega)
    intro full
    have large := N.large i
    rw [List.length_cons] at full
    have ne : A.xs i ≠ [] := by intro nil; rw [nil] at full; simp at full; omega
    have merged := N.merge i (v::A.xs i) full good
    have merge0 : N.allowed i (add (aggregate (N.base i) (v::A.xs i)) (zero d)) := merged
    rw [push_eq] at merge0
    obtain ⟨u,trace,b⟩ := A.carry i ne _ merge0
    have lt := optimal u (.frozen trace slot (restore (zero d)))
    omega
  refine ⟨⟨insertAt A.xs i v,by rw [mass_insert,A.count],?_,?_,?_⟩⟩
  · intro j
    by_cases eq : j = i
    · subst j; simpa [insertAt] using strict
    · simpa [insertAt,eq] using A.small j
  · intro j w hw
    by_cases eq : j = i
    · subst j; exact good _ (by simpa [insertAt] using hw)
    · exact A.good j w (by simpa [insertAt,eq] using hw)
  · intro j ne e legal
    by_cases eq : j = i
    · subst j
      simp only [insertAt,ite_true,List.length_cons] at legal ⊢
      by_cases nil : A.xs i = []
      · rw [nil,only_eq dom] at legal
        refine ⟨k+1,.free before slot legal ?_,by simp [nil]⟩
        intro l
        have := h l
        simp only [add]
        omega
      · rw [push_eq] at legal
        obtain ⟨u,trace,b⟩ := A.carry i nil _ legal
        exact ⟨u,.frozen trace slot (restore e),by omega⟩
    · simp only [insertAt,ite_eq_right eq] at ne legal ⊢
      obtain ⟨u,trace,b⟩ := A.carry j ne _ legal
      exact ⟨u+1,.free trace slot ok (h.shift e),by omega⟩


theorem record_of_optimal (t : Run N p x k r z) (opt : Optimal N p x k r z) :
    Nonempty (Record N p x k r z) := by
  induction t with
  | nil =>
    refine ⟨⟨fun _ => [],?_,?_,by simp,by simp⟩⟩
    · unfold mass
      generalize List.finRange m = l
      induction l <;> simp_all
    · intro i
      have := N.large i
      simp
      omega
  | edge _ rule eq ih =>
    obtain ⟨A⟩ := ih (fun u t => opt u (.edge t rule eq))
    exact ⟨A.advance (fun _ e t => .edge t rule (eq.shift e))⟩
  | frozen _ slot eq ih =>
    obtain ⟨A⟩ := ih (fun u t => opt u (.frozen t slot eq))
    exact ⟨A.advance (fun _ e t => .frozen t slot (eq.shift e))⟩
  | free t slot valid eq ih =>
    obtain ⟨A⟩ := ih (fun u trace => Nat.le_of_succ_le_succ (opt (u+1) (.free trace slot valid eq)))
    obtain ⟨i,place,ok,mem⟩ := N.cover _ _ _ _ _ slot valid
    exact A.select t opt place ok mem eq

def bound (N : Network Q d m) := ((List.finRange m).map fun i => N.modulus i - 1).sum

theorem compress (t : Run N p x k r z) : ∃ n ≤ bound N, Run N p x n r z := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases shorter : ∃ n < k, Run N p x n r z
    · obtain ⟨n,lt,u⟩ := shorter
      exact ih n lt u
    have opt : Optimal N p x k r z :=
      fun u trace => Nat.le_of_not_gt (fun lt => shorter ⟨u,lt,trace⟩)
    obtain ⟨A⟩ := record_of_optimal t opt
    have aux (l : List (Fin m)) : (l.map fun i => (A.xs i).length).sum ≤
        (l.map fun i => N.modulus i-1).sum := by
      induction l with
      | nil => exact Nat.le_refl _
      | cons i l ih =>
        simp only [List.map_cons,List.sum_cons]
        have := A.small i
        omega
    exact ⟨k,A.count ▸ (show mass A.xs ≤ bound N from aux _),t⟩

def sideNetwork {G : Grammar Q d} {C : Palette G m} (cover : Covers C)
    (h : Nat) (pos : 1 ≤ h) : Network Q d m where
  fixed := G.unary
  slot i p r a := G.pair p (C i).state r a ∨ G.pair (C i).state p r a
  allowed i := AtMost G h (C i).state
  member i := (C i).member
  base i := (C i).base
  modulus i := (C i).modulus
  large i := (C i).large
  baseOK i := (C i).valid.weaken (Nat.zero_le _)
  lower i := (C i).dominates
  cover i p q a y slot legal := by
    obtain ⟨j,eq,mem⟩ := cover _ _ _ legal
    exact ⟨j,by rwa [eq],by rwa [eq],mem⟩
  merge i ys len all := (C i).batch h ys pos len (fun y hy => (all y hy).symm)

theorem side_sound {G : Grammar Q d} {C : Palette G m} {cover : Covers C} {pos : 1 ≤ h}
    (start : AtMost G 0 p x) (t : Run (sideNetwork cover h pos) p x k q y) :
    AtMost G (h+1) q y := by
  induction t with
  | nil => exact start.weaken (by omega)
  | edge _ e eq ih =>
    exact .one e ih (fun j => by simpa [zero] using eq j)
  | frozen _ slot eq ih => exact .two slot ih ((sideNetwork cover h pos).baseOK _) eq
  | free _ slot ok eq ih => exact .two slot ih ok eq

theorem side_trace {G : Grammar Q d} {C : Palette G m} (cover : Covers C)
    (pos : 1 ≤ h) (t : AtMost G k q y) (le : k ≤ h+1) :
    ∃ p x n, AtMost G 0 p x ∧ Run (sideNetwork cover h pos) p x n q y := by
  induction t with
  | start init => exact ⟨_,_,0,.start init,.nil⟩
  | up _ ih => exact ih (by omega)
  | one edge _ eq ih =>
    obtain ⟨p,x,n,b,t⟩ := ih le
    exact ⟨p,x,n,b,.edge t edge (fun j => by simpa [zero] using eq j)⟩
  | @two p q r a k x y z e _ side eq ih _ =>
    obtain ⟨u,v,n,b,t⟩ := ih le
    obtain ⟨i,rfl,_⟩ := cover k q y side
    exact ⟨u,v,n+1,b,.free (i := i) t e (side.weaken (by omega : k ≤ h)) eq⟩

theorem bounded_sides {G : Grammar Q d} {C : Palette G m} (cover : Covers C)
    (pos : 1 ≤ h) (r : Q) (z : Vec d) :
    AtMost G (h+1) r z ↔ ∃ p x n, AtMost G 0 p x ∧ n ≤ limit C ∧
      Run (sideNetwork cover h pos) p x n r z := by
  constructor
  · intro t
    obtain ⟨p,x,_,start,trace⟩ := side_trace cover pos t (Nat.le_refl _)
    obtain ⟨n,le,compressed⟩ := compress trace
    exact ⟨p,x,n,start,le,compressed⟩
  · rintro ⟨_,_,_,start,_,trace⟩
    exact side_sound start trace

end AckermannBVASS.Spine
