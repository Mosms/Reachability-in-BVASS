import BoxUnary
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}

def ClosedAt (B : Nat) (T : Table D d q) (P : Fin q → Vec d → Prop) :=
  ∀ t ∈ T, ∀ v x, Cut B B t.2 v → norm x ≤ B →
    ∀ l : List (Fin q × Vec d), l.map Prod.fst = t.1.children →
    (∀ a ∈ l, P a.1 a.2) → equation t.1.update v (l.map Prod.snd) x → P t.1.target x

def Safe (B : Nat) (P : Fin q → Vec d → Prop) (A : Sets D d q) :=
  ∀ p x, Cut B B (A p) x → P p x

theorem ClosedAt.label (h : ClosedAt B T P) {t} (u : t ∈ labels T l r)
    (m : Cut B B t.2 v) (sz : norm x ≤ B) (L : List (Fin q × Vec d))
    (a : L.map Prod.fst = l) (b : ∀ z ∈ L, P z.1 z.2)
    (e : equation t.1.update v (L.map Prod.snd) x) : P r x := by
  obtain ⟨i,j⟩ := List.mem_filter.mp u
  obtain ⟨c,d⟩ := Bool.and_eq_true_iff.mp j
  rw [← beq_iff_eq.mp d]
  exact h t i v x m sz L (a.trans (beq_iff_eq.mp c).symm) b e

theorem ClosedAt.singles (h : ClosedAt B T P) : Respects B P (Rows.singles T) := by
  intro t u x v y b m sz e
  simp only [Rows.singles,collect,List.mem_flatMap,liftRows,List.mem_map] at u
  obtain ⟨p,_,r,_,t,u,rfl⟩ := u
  apply h.label u m sz [(p,x)] rfl (by simpa using b)
  intro j
  have g : (y j : Int) = x j + (v j : Int) + t.1.update j := e j
  simp [sumList]; omega

theorem ClosedAt.pair (h : ClosedAt B T P) {t} {s : Fin q}
    (u : t ∈ labels T [p,s] r ++ labels T [s,p] r)
    (m : Cut B B t.2 v) (sz : norm y ≤ B) (a : P p x) (b : P s z)
    (e : ∀ j, (y j : Int) = x j + (z j : Int) + (v j : Int) + t.1.update j) : P r y := by
  rcases List.mem_append.mp u with o|o
  · apply h.label o m sz [(p,x),(s,z)] rfl (by simp [a,b])
    intro j; have := e j; simp [sumList]; omega
  apply h.label o m sz [(s,z),(p,x)] rfl (by simp [a,b])
  intro j; have := e j; simp [sumList]; omega

theorem ClosedAt.extend (h : ClosedAt B T P) {s : Fin n → Fin q} {H : Fin n → Form D d}
    (g : ∀ i z, Cut B B (H i) z → P (s i) z) : Respects B P (extendRows T s H) := by
  intro t u x w y a f sz e
  rcases List.mem_append.mp u with o|o
  · exact h.singles _ o _ _ _ a f sz e
  simp only [List.mem_flatMap,List.mem_map,twins,collect,liftRows] at o
  obtain ⟨i,_,t,⟨p,_,r,_,row,m,rfl⟩,rfl⟩ := o
  obtain ⟨v,b,c⟩ := Cut.post f
  obtain ⟨z,k,l⟩ := CR.act c
  apply h.pair m b sz a (g i _ k)
  intro j
  have t : (y j : Int) = x j + (w j : Int) + row.1.update j := e j
  have z' := l j; dsimp at z'; omega

theorem ClosedAt.seed (h : ClosedAt B T P) (g : Safe B P A) : Safe B P (Rows.seed T A) := by
  intro r y m
  obtain ⟨f,l,u⟩ := m.union
  rcases List.mem_cons.mp l with rfl|l
  · exact g _ _ u
  obtain rfl := List.mem_singleton.mp l
  obtain ⟨t,l,b⟩ := Cut.union u
  obtain ⟨x,a,c⟩ := b.post
  obtain rfl := (point_spec ..).mp a.sound
  obtain ⟨v,o,e⟩ := c.act
  apply h.label l o m.small [] rfl (by simp)
  intro j; have := e j; simp [zero] at this; simp [sumList]; omega

end AckermannBVASS.ClockTM
