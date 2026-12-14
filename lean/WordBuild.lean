import ClockPhysical
import BoundedOne.Complexity.Applications.Machine.WordOperations
namespace AckermannBVASS.ClockTM
open BoundedOne WordProgram LinearBVASS
variable {X I : Type} {n : X → Nat} {G : I → X → Word} {f g : X → Word}


def Free (ρ : I → Fin m) (L : List (Fin m)) := L.Nodup ∧ ∀ i, ρ i ∉ L
def Clean (s : Bank m) (L : List (Fin m)) := ∀ i ∈ L, s i = []
def Holds (s : Bank m) (ρ : I → Fin m) (G : I → X → Word) (x : X) := ∀ i, s (ρ i) = G i x

def Build (n : X → Nat) (G : I → X → Word) (f : X → Word) :=
  ∃ (k : Nat) (cost : X → Nat), Elementary n cost ∧ ∀ {m} (ρ : I → Fin m)
    (j : Fin m) (L : List (Fin m)), Free ρ (j::L) → k ≤ L.length →
    ∃ cmd : Cmd m, ∀ x s, Holds s ρ G x → Clean s (j::L) →
      ∃ u, Run cmd s u (put s j (f x)) ∧ u ≤ cost x

variable {ρ : I → Fin m} {j a b : Fin m} {L : List (Fin m)} {s : Bank m}

theorem Free.tail (h : Free ρ (j::L)) : Free ρ L :=
  ⟨(List.nodup_cons.mp h.1).2, fun i g => h.2 i (List.mem_cons_of_mem _ g)⟩

theorem Free.head (h : Free ρ (j::L)) (i : I) : ρ i ≠ j :=
  fun e => h.2 i (List.mem_cons.mpr (.inl e))

theorem Free.dropSecond (h : Free ρ (j::a::L)) : Free ρ (j::L) :=
  ⟨h.1.sublist (.cons_cons _ (.cons _ (.refl _))),fun i m =>
    h.2 i (by rcases List.mem_cons.mp m with g|g <;> simp [g])⟩

theorem Free.ne (h : Free ρ (j::a::L)) : j ≠ a :=
  fun g => (List.nodup_cons.mp h.1).1 (List.mem_cons.mpr (.inl g))

theorem Clean.head (h : Clean s (j::L)) : s j = [] := h _ List.mem_cons_self

theorem Clean.tail (h : Clean s (j::L)) : Clean s L :=
  fun _ m => h _ (List.mem_cons_of_mem _ m)

theorem Clean.set (h : Clean s (j::L)) (nd : (j::L).Nodup) (w : Word) :
    Clean (put s j w) L := by
  intro i m
  have ne : i ≠ j := by rintro rfl; exact (List.nodup_cons.mp nd).1 m
  rw [put_other _ ne]; exact h.tail _ m

theorem Holds.set (h : Holds s ρ G x) (ne : ∀ i, ρ i ≠ j) (w : Word) :
    Holds (put s j w) ρ G x := fun i => (put_other _ (ne i) _).trans (h i)

theorem Build.var (i : I) (small : Elementary n (fun x => (G i x).length)) :
    Build n G (G i) := by
  refine ⟨1,_,(LinearBVASS.fixed 2).times small,?_⟩
  intro m ρ j L free len
  cases L with
  | nil => contradiction
  | cons t L =>
    refine ⟨WordProgram.copy (ρ i) j t,?_⟩
    intro x s h c
    have r := copy_run _ _ _ (free.head i) (free.tail.head i) free.ne s c.tail.head
    rw [h i,c.head,List.append_nil] at r
    exact ⟨_,r,Nat.le_refl _⟩

theorem Build.const (w : Word) : Build n G (fun _ => w) := by
  refine ⟨0,_,LinearBVASS.fixed w.length,?_⟩
  intro m ρ j L free len
  refine ⟨literal j w,?_⟩
  intro x s _ c
  have r := literal_run j w s
  rw [c.head,List.append_nil] at r
  exact ⟨_,r,Nat.le_refl _⟩

theorem Build.ext (h : Build n G f) (e : ∀ x, f x = g x) : Build n G g :=
  (funext e : f = g) ▸ h

theorem Build.pull {Y J : Type} {u : Y → Nat} {H : J → Y → Word}
    (h : Build n G f) (p : Y → X) (r : I → J)
    (small : Elementary u (fun y => n (p y)))
    (ctx : ∀ i y, H (r i) y = G i (p y)) :
    Build u H (fun y => f (p y)) := by
  obtain ⟨k,c,ec,code⟩ := h
  refine ⟨k,_,ec.compose (p := p) small,?_⟩
  intro m ρ j L free len
  obtain ⟨cmd,run⟩ := code (ρ ∘ r) j L ⟨free.1,fun i => free.2 (r i)⟩ len
  exact ⟨cmd,fun y s fits clean => run _ s (fun i => (fits (r i)).trans (ctx i y)) clean⟩

end AckermannBVASS.ClockTM

