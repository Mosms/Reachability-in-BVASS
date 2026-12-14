import BoxRows
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}

open Rank
theorem Safe.children (g : Safe B P A) (l : List (Fin q)) (h : Cut B B (Height.children A l) x) :
    ∃ u : List (Fin q × Vec d), u.map Prod.fst = l ∧ (∀ z ∈ u, P z.1 z.2) ∧
      sumList (u.map Prod.snd) = x := by
  induction l generalizing x with
  | nil =>
    obtain rfl := (point_spec ..).mp h.sound
    exact ⟨[],rfl,by simp,by funext; simp [sumList,zero]⟩
  | cons p l ih =>
    rw [Height.children] at h
    obtain ⟨y,a,b⟩ := h.post
    obtain ⟨z,m,e⟩ := b.act
    obtain ⟨u,t,v,f⟩ := ih m
    refine ⟨(p,y)::u,by simp [t],?_,?_⟩
    · intro w i
      rcases List.mem_cons.mp i with rfl|j
      · exact g _ _ a
      exact v w j
    funext i
    have k := e i
    change (x i : Int) = y i + (z i : Int) + 0 at k
    simp only [List.map_cons,sumList,List.sum_cons]
    unfold sumList at f
    rw [← f] at k; dsimp at k
    omega

theorem ClosedAt.height (h : ClosedAt B T P) (n : Nat) :
    Safe B P (Height.roots T n) := by
  induction n with
  | zero =>
    intro p x u
    rw [Height.roots] at u
    obtain ⟨_,m,_⟩ := u.union; contradiction
  | succ n ih =>
    intro p x u
    rw [Height.roots] at u
    obtain ⟨t,l,f⟩ := u.union
    obtain ⟨a,b⟩ := List.mem_filter.mp l
    obtain ⟨y,g,k⟩ := f.post
    obtain ⟨v,m,e⟩ := k.act
    obtain ⟨L,z,r,t'⟩ := ih.children _ g
    rw [← beq_iff_eq.mp b]
    apply h t a v x m u.small L z r
    intro j; rw [t']; have := e j; omega

variable {G : Grammar (Fin q) d} {C : Palette G m}

theorem ClosedAt.actions (h : ClosedAt B T P) (g : Safe B P A) :
    Transfers B B P (Trees.actions C (pairs T) A) := by
  intro p r x y t a
  obtain ⟨i,_,f⟩ := Cut.union t
  obtain ⟨u,v,w⟩ := CR.chain f
  obtain ⟨z,b,e⟩ := v.act
  obtain ⟨row,l,k⟩ := Cut.union w
  obtain ⟨s,c,d⟩ := CR.act k
  apply h.pair l c t.end_bound a (g _ _ b)
  intro j
  have m := e j; dsimp at m
  have := d j; omega

theorem ClosedAt.layers (h : ClosedAt B T P) {H : Matrix D d q} {I : Sets D d q}
    (t : Transfers B B P H) (u : Safe B P I) (g : Safe B P A) (n : Nat) :
    Safe B P (Trees.layers C (pairs T) H I A n) := by
  induction n with
  | zero => exact g
  | succ n ih => exact fun _ _ m => (t.unrolled (h.actions ih) _).apply u m

def ReadyRows (solve : Unary.Solver D d) (B : Nat) (L : Unary.Input D d q) :=
  ∀ t ∈ L, Solid solve B t.label

theorem ClosedAt.first (h : ClosedAt B T P) (g : Safe B P A)
    (a : ReadyRows solve B (Rows.singles T)) (le : d ≤ D) :
    Safe B P (applyTo (Unary.compile solve (Rows.singles T) le) (Rows.seed T A)) :=
  fun _ _ t => (h.singles.compile a le).apply (h.seed g) t

theorem ClosedAt.next (h : ClosedAt B T P) (g : Safe B P A)
    (a : ReadyRows solve B (extendRows T id A)) (le : d ≤ D) :
    Safe B P (Strata.grow T solve le A) :=
  fun _ _ t => ((h.extend (s := id) (H := A) g).compile a le).apply g t

end AckermannBVASS.ClockTM
