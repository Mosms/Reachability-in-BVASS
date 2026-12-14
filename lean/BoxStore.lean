import BoxCatalogue
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
open Joint Joint.Effective Joint.Effective.Geometric Relations Rows
variable {D d e k B M : Nat} {F : Form D d} {G : Form D e} {x : Vec d}

open Spine Invariant
variable {q : Nat} {p r : Fin q} {y : Vec d}
open Trees
variable {P : Fin q → Vec d → Prop} {L : Unary.Input D d q} {solve : Unary.Solver D d}
variable {T : Table D d q} {A : Sets D d q}
variable {K : Fin m → Store.Key q n} {sel : Fin n → Fin d}

def kept (K : Fin m → Store.Key q n) (P : Fin q → Vec d → Prop) (i : Fin m) (x : Vec d) :=
  if (K i).cut then x = zero d else P (K i).state x

theorem Cut.unguard (h : Cut B B (Store.guard sel u a v F) x) : Cut B B F x := by
  obtain ⟨y,z,⟨f,_⟩,_,rfl⟩ := h.join
  rw [show project (Fin.castAdd 0) (pack y z) = y from funext fun _ => pack_l ..]
  exact f

theorem attach_keep (g : Safe B P A) (l : List (Fin m × Vec d))
    (kids : ∀ z ∈ l, kept K P z.1 z.2)
    (t : Cut B B (Store.attach K A (l.map Prod.fst) F) x) :
    ∃ (u : List (Fin q × Vec d)) (v : Vec d), u.map Prod.fst = Store.states K (l.map Prod.fst) ∧
      (∀ z ∈ u, P z.1 z.2) ∧ Cut B B F v ∧
      ∀ j, x j + sumList (l.map Prod.snd) j = v j + sumList (u.map Prod.snd) j := by
  induction l generalizing x with
  | nil => exact ⟨[],x,rfl,by simp,t,fun _ => rfl⟩
  | cons z l ih =>
    obtain ⟨i,y⟩ := z
    simp only [List.map_cons,Store.attach] at t
    obtain ⟨b,f,h⟩ := t.post
    obtain ⟨w,m,e⟩ := h.act
    obtain ⟨u,v,s,a,r,d⟩ := ih (fun z k => kids _ (List.mem_cons_of_mem _ k)) f
    have y' : kept K P i y := kids (i,y) List.mem_cons_self
    have p : P (K i).state (add w y) := by
      unfold kept at y'
      unfold Store.offset at m
      split at m
      · next t =>
          rw [ite_eq_left t] at y'
          subst y
          rw [show add w (zero _) = w by funext; simp [add,zero]]; exact g _ _ m
      · next t =>
          rw [ite_eq_right t] at y'
          obtain rfl := (point_spec ..).mp m.sound
          rw [show add (zero _) y = y by funext; simp [add,zero]]; exact y'
    refine ⟨((K i).state,add w y)::u,v,by simp [Store.states] at s ⊢; exact s,?_,r,?_⟩
    · intro z t; rcases List.mem_cons.mp t with rfl|k
      · exact p
      exact a _ k
    intro j
    have h := e j; dsimp at h
    have q := d j
    simp [sumList,add] at q ⊢
    omega

theorem ClosedAt.store (h : ClosedAt B T P) (g : Safe B P A) :
    ClosedAt B (Store.table K A sel T) (kept K P) := by
  intro t m v x a sz l s kids e
  obtain ⟨is,_,b⟩ := List.mem_flatMap.mp m
  obtain ⟨i,_,w⟩ := List.mem_flatMap.mp b
  unfold Store.rowsAt at w
  split at w
  · next c =>
      split at w
      · next u =>
          obtain rfl := List.mem_singleton.mp w
          have z := (point_spec ..).mp a.sound
          subst v
          have f : l = [] := List.map_eq_nil_iff.mp (s.trans (List.isEmpty_iff.mp u))
          subst l
          change kept K P i x
          rw [kept,ite_eq_left c]
          funext j; have z := e j; simpa [sumList,zero] using z
      contradiction
  · next c =>
      obtain ⟨row,o,rfl⟩ := List.mem_map.mp w
      change l.map Prod.fst = is at s
      subst is
      obtain ⟨u,b,s,y,f,z⟩ := attach_keep g l kids a.unguard
      change kept K P i x
      rw [kept,ite_eq_right c]
      apply h.label o f sz u s y
      intro j
      have t := e j
      change (x j : Int) = row.1.update j + v j + sumList (l.map Prod.snd) j at t
      have := z j; omega


theorem Safe.answer (g : Safe B P A) {test : Fin q → Vec n → Bool}
    {Y : Sets D d (Store.index q n H test).length}
    (u : Safe B (kept (Store.lookup q n H test) P) Y) :
    Safe B P (Store.answer H test A Y) := by
  intro p x t
  obtain ⟨i,_,f⟩ := t.union
  cases i with
  | true => exact g _ _ f
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at f
    obtain ⟨z,m,e⟩ := f.union
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2
    have l := u _ _ e
    rw [kept,ite_eq_right (by simpa using a),beq_iff_eq.mp b] at l
    exact l

theorem ClosedAt.sample (h : ClosedAt B T P) (g : Safe B P A) (sel : Fin n → Fin d) (H : Nat) :
    Safe B P (Store.sample sel T H A) :=
  g.answer ((h.store (sel := sel) g).height _)

def Listed (P : Fin q → Vec d → Prop) (L : List (Fin q × Vec d)) :=
  ∀ z ∈ L, P z.1 z.2

theorem ClosedAt.leaves (h : ClosedAt B T P) (l : Listed P marks) :
    ClosedAt B (Siblings.withLeaves T marks) P := by
  intro t m v x a sz u e f g
  rcases List.mem_append.mp m with b|b
  · exact h _ b _ _ a sz _ e f g
  obtain ⟨z,k,rfl⟩ := List.mem_map.mp b
  obtain rfl := (point_spec ..).mp a.sound
  have eq : u = [] := List.map_eq_nil_iff.mp e
  subst u
  have y : x = z.2 := by
    funext j; have w := g j
    simp [Siblings.singletonRow,sumList] at w; omega
  rw [y]
  exact l _ k

end AckermannBVASS.ClockTM
